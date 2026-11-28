"""Replay internal-three.csv. With --solver, prove the upper bounds by checked LRAT.

Requires Python 3.9+ and, for proof generation, CaDiCaL 2.1.2 with LRAT support.
The maximum in each row is relative to the particular four-free support in that row.
"""

import argparse
import csv
import hashlib
from itertools import combinations
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def require(test, message):
    if not test:
        raise ValueError(message)


def reconstruct(row):
    n = int(row["N"])
    sites = list(map(int, row["published_support"].split()))
    witness = list(map(int, row["three_free_witness"].split()))
    lower = int(row["verified_witness_size"])
    upper = int(row["SAT_upper_on_this_support"])
    require(sites and sites == sorted(set(sites)) and 1 <= sites[0] <= sites[-1] <= n,
            "invalid support sites")
    require(len(sites) == int(row["published_four_free_size"]), "incorrect support cardinality")
    require(witness == sorted(set(witness)) and set(witness) <= set(sites), "invalid witness sites")
    require(len(witness) == lower == upper, "inconsistent upper and lower bounds")
    require(int(row["whole_interval_r3"]) - lower == int(row["r3_minus_internal_max"]),
            "inconsistent reported gap")
    selected = set(witness)
    require(all(2*b-a not in selected for a, b in combinations(witness, 2)),
            "witness contains a triple")
    index = {v: i for i, v in enumerate(sites, 1)}
    clauses = []
    for a, b in combinations(sites, 2):
        c = 2*b-a
        if c in index:
            require(3*b-2*a not in index, "support contains a four-term progression")
            clauses.append((-index[a], -index[b], -index[c]))
    require(len(clauses) == int(row["increasing_triples_in_support"]), "incorrect triple count")

    # The first variables select sites. A subtree's j-th output is forced
    # whenever at least j leaves are missing. For every selection the actual
    # subtree counts also satisfy every implication, so this encodes both ways.
    variables = len(sites)
    target = upper + 1
    cap = len(sites) - target + 1

    def totalize(leaves):
        nonlocal variables
        if len(leaves) == 1:
            return leaves
        middle = len(leaves) // 2
        left = totalize(leaves[:middle])
        right = totalize(leaves[middle:])
        width = min(len(leaves), cap)
        out = list(range(variables + 1, variables + width + 1))
        variables += width
        for i in range(len(left) + 1):
            for j in range(min(len(right), width - i) + 1):
                if not i + j:
                    continue
                clause = []
                if i:
                    clause.append(-left[i-1])
                if j:
                    clause.append(-right[j-1])
                clauses.append(tuple(clause + [out[i+j-1]]))
        return out

    if cap <= 0:
        clauses.append(())
    else:
        outputs = totalize([-i for i in range(1, len(sites) + 1)])
        clauses.append((-outputs[cap-1],))
    lines = ["c variable i selects the i-th site in the following list",
             "c sites " + " ".join(map(str, sites)), f"c required size >= {target}",
             f"p cnf {variables} {len(clauses)}"]
    lines.extend(" ".join(map(str, (*clause, 0))) for clause in clauses)
    dimacs = ("\n".join(lines) + "\n").encode("ascii")
    require(hashlib.sha256(dimacs).hexdigest() == row["upper_CNF_SHA256"],
            "upper-CNF SHA-256 mismatch")
    return variables, clauses, dimacs


def verify_rup(clause, hints, live):
    # Assume the negation of each literal of the candidate clause. Each cited
    # antecedent must then be unit, until the final antecedent is falsified.
    truth = {-lit for lit in clause}
    require(len(truth) == len(clause) and all(-lit not in truth for lit in truth),
            "repeated or opposite literals in an addition")
    for pos, hint in enumerate(hints):
        require(hint > 0, "RAT hints and zero hints are unsupported")
        premise = live.get(hint)
        require(premise is not None, f"unknown or deleted hint {hint}")
        unit = 0
        for lit in premise:
            if lit in truth:
                raise ValueError(f"hint {hint} is already satisfied")
            if -lit not in truth:
                require(not unit, f"hint {hint} is not unit")
                unit = lit
        if not unit:
            require(pos == len(hints)-1, "extra hints after the conflict")
            return
        truth.add(unit)
    raise ValueError("propagation never produced a conflict")


BAD_BYTE = re.compile(rb"[^0-9d\- \t\r\n]")


def replay(path, variables, clauses):
    live = dict(enumerate(clauses, start=1))
    latest = len(clauses)
    additions = deletions = 0
    empty = False
    with path.open("rb") as stream:
        for line_no, line in enumerate(stream, 1):
            fields = line.split()
            if not fields or fields[0] == b"c":
                continue
            try:
                require(not BAD_BYTE.search(line), "invalid character in LRAT action")
                require(len(fields) >= 3 and fields[-1] == b"0", "missing LRAT terminator")
                identifier = int(fields[0])
                if fields[1] == b"d":
                    require(identifier == latest, "invalid deletion position")
                    for field in fields[2:-1]:
                        removed = int(field)
                        require(removed in live, f"deleting unknown clause {removed}")
                        del live[removed]
                        deletions += 1
                    continue
                require(identifier > latest, "clause IDs must increase")
                end = fields.index(b"0", 1)
                require(end < len(fields)-1, "missing hint list")
                clause = tuple(map(int, fields[1:end]))
                require(all(0 < abs(v) <= variables for v in clause), "invalid clause literal")
                hints = list(map(int, fields[end+1:-1]))
                verify_rup(clause, hints, live)
                live[identifier] = clause
                latest = identifier
                additions += 1
                if not clause:
                    empty = True
            except ValueError as exc:
                raise ValueError(f"{path.name}, line {line_no}: {exc}") from exc
    require(empty, "no verified empty clause")
    return additions, deletions


def check_row(row, args, work):
    n = int(row["N"])
    variables, clauses, dimacs = reconstruct(row)
    if not args.solver and not args.read_traces:
        return f"N={n} witness and CNF digest checked"
    trace = work / f"N{n}.lrat"
    if args.read_traces:
        trace = args.read_traces / trace.name
    else:
        cnf = work / f"N{n}.cnf"
        cnf.write_bytes(dimacs)
        cmd = [args.solver, "-q", "--plain", "--lrat", "--no-binary", str(cnf), str(trace)]
        run = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             timeout=args.seconds)
        require(run.returncode == 20 and b"s UNSATISFIABLE" in run.stdout.splitlines(),
                f"CaDiCaL did not return UNSAT (exit {run.returncode})")
    additions, deletions = replay(trace, variables, clauses)
    if args.keep_traces:
        args.keep_traces.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(trace, args.keep_traces / trace.name)
    return f"N={n} verified internal maximum {row['verified_witness_size']}, {additions} RUP additions, {deletions} deletions"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--csv", type=Path, default=Path(__file__).with_name("internal-three.csv"))
    p.add_argument("--n", type=int, help="verify just this interval length")
    source = p.add_mutually_exclusive_group()
    source.add_argument("--solver", help="CaDiCaL executable path or command name")
    source.add_argument("--read-traces", type=Path, help="replay saved N<number>.lrat files")
    p.add_argument("--keep-traces", type=Path, help="retain verified solver-generated ASCII traces")
    p.add_argument("--seconds", type=int, default=300, help="solver time limit per row")
    args = p.parse_args()
    if args.seconds <= 0 or (args.keep_traces and not args.solver):
        p.error("require a positive time limit; --keep-traces requires --solver")
    seen = set()
    with args.csv.open(encoding="utf-8-sig", newline="") as data:
        for row in csv.DictReader(data):
            n = int(row["N"])
            if args.n is not None and args.n != n:
                continue
            require(n not in seen, f"duplicate row for N={n}")
            seen.add(n)
            with tempfile.TemporaryDirectory() as work:
                print(check_row(row, args, Path(work)), flush=True)
    require(seen, "no matching CSV rows")


if __name__ == "__main__":
    main()
