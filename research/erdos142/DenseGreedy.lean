import Mathlib
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.NormNum
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

/-!
# Increasing greedy selection on dense four-term-progression-free sets

For every natural number `q`, `DoubleGreedy.dense_arbitrarily_bad` constructs a finite
support `S ⊆ {1, …, N}` with `N < S.card ^ 2`. The support contains no nonconstant
four-term progression. Scanning its points in increasing order and accepting each
one compatible with three-term-progression-freeness selects a set `B`. A different
three-term-progression-free subset `W ⊆ S` satisfies `q * B.card < W.card`.

The initial support uses powers of eight and one progression completion for each
pair of powers. Its greedy set has size `m` and its maximum three-term-free
subset has size `m.choose 2 + 1` for `m > 0`. The greedy scan follows Left to
Solve team notes 195318 and 195327.

The density increase uses two copies of the support in the intervals `[1, N]`
and `[2*N+1, 3*N]`. Every three-term progression lies in a single copy.
The greedy set and the witness therefore both double in size. After three such
steps, the interval length has grown by 27 and the square of the support size
by 64. Iteration yields the stated density with the same size ratio.
-/


namespace SharpGreedy

def block (j : ℕ) : Finset ℕ := (Finset.range (j+1)).image fun i => 2*8^j-8^i
def support (m : ℕ) := (Finset.range m).biUnion block
def bases (m : ℕ) := (Finset.range m).image fun i => 8^i

theorem pow_step {i j : ℕ} (h : i < j) : 8 * 8^i ≤ 8^j := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) h

theorem mem_block_bounds {j x : ℕ} (hx : x ∈ block j) : 8^j ≤ x ∧ x < 2*8^j := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  have hij := Finset.mem_range.mp hi
  have hp : 8^i ≤ 8^j := Nat.pow_le_pow_right (by decide) (by omega)
  have hi0 : 0 < 8^i := Nat.pow_pos (by decide)
  omega

end SharpGreedy


namespace TriangularGreedy

open Finset

def ThreeFree (B : Finset ℕ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ x ∈ B, a < b → b < x → a + x ≠ 2 * b

/-- Each rejected site completes a progression with two earlier accepted sites. -/
def Greedy (S B : Finset ℕ) : Prop :=
  B ⊆ S ∧ ThreeFree B ∧
    ∀ x ∈ S, x ∉ B → ∃ a ∈ B, ∃ b ∈ B, a < b ∧ b < x ∧ a + x = 2 * b

/-- The increasing scan from Left to Solve teammate notes 195318 and 195327. -/
theorem greedy_exists (S : Finset ℕ) : ∃ B, Greedy S B := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅, subset_rfl, by simp [ThreeFree], by simp⟩
  | insert x S hx ih =>
    obtain ⟨B, hBS, hfree, hskip⟩ := ih
    by_cases h : ∃ a ∈ B, ∃ b ∈ B, a < b ∧ b < x ∧ a + x = 2 * b
    · refine ⟨B, hBS.trans (subset_insert _ _), hfree, ?_⟩
      intro y hy hyB
      rcases mem_insert.mp hy with rfl | hy
      · exact h
      · exact hskip y hy hyB
    · have below {a b : ℕ} (ha : a ∈ insert x B) (hb : b ∈ insert x B)
          (hab : a < b) : a ∈ B := by
        rcases mem_insert.mp ha with rfl | ha
        · rcases mem_insert.mp hb with rfl | hb
          · omega
          · exact ((hx _ (hBS hb)).not_gt hab).elim
        · exact ha
      refine ⟨insert x B, insert_subset_insert _ hBS, ?_, ?_⟩
      · intro a ha b hb c hc hab hbc he
        have ha' := below ha hb hab
        have hb' := below hb hc hbc
        rcases mem_insert.mp hc with rfl | hc
        · exact h ⟨a, ha', b, hb', hab, hbc, he⟩
        · exact hfree a ha' b hb' c hc hab hbc he
      · intro y hy hyB
        have hyS := (mem_insert.mp hy).resolve_left (fun e => hyB (e ▸ mem_insert_self _ _))
        obtain ⟨a, ha, b, hb, hw⟩ := hskip y hyS (fun hy' => hyB (mem_insert_of_mem hy'))
        exact ⟨a, mem_insert_of_mem ha, b, mem_insert_of_mem hb, hw⟩

theorem greedy_unique {S B D : Finset ℕ} (hB : Greedy S B) (hD : Greedy S D) : B = D := by
  ext x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    constructor
    · intro hx
      by_contra hn
      obtain ⟨a, ha, b, hb, hab, hbx, he⟩ := hD.2.2 x (hB.1 hx) hn
      exact hB.2.1 a ((ih a (hab.trans hbx)).mpr ha) b ((ih b hbx).mpr hb) x hx hab hbx he
    · intro hx
      by_contra hn
      obtain ⟨a, ha, b, hb, hab, hbx, he⟩ := hB.2.2 x (hD.1 hx) hn
      exact hD.2.1 a ((ih a (hab.trans hbx)).mp ha) b ((ih b hbx).mp hb) x hx hab hbx he

/-- Only strictly increasing pairs can account for a rejected site. -/
theorem rejected_card {S B : Finset ℕ} (h : Greedy S B) : (S \ B).card ≤ B.card.choose 2 := by
  let P := (B ×ˢ B).filter (fun p : ℕ × ℕ => p.1 < p.2)
  have hsub : S \ B ⊆ P.image (fun p => 2 * p.2 - p.1) := by
    intro x hx
    obtain ⟨hxS, hxB⟩ := mem_sdiff.mp hx
    obtain ⟨a, ha, b, hb, hab, _, he⟩ := h.2.2 x hxS hxB
    exact mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩, hab⟩, by dsimp; omega⟩
  calc
    (S \ B).card ≤ (P.image (fun p => 2 * p.2 - p.1)).card := card_le_card hsub
    _ ≤ P.card := card_image_le
    _ = B.card.choose 2 := card_product_filter_lt

theorem triangle_succ (t : ℕ) : (t+1).choose 2 = t + t.choose 2 := by
  rw [Nat.choose_succ_succ' t 1, Nat.choose_one_right]

theorem triangle_eq (t : ℕ) : (t+1).choose 2 = t*(t+1)/2 := by
  rw [Nat.choose_two_right]
  simp [Nat.mul_comm]

theorem greedy_size {S B : Finset ℕ} (h : Greedy S B) :
    S.card ≤ B.card * (B.card+1) / 2 := by
  rw [← triangle_eq, triangle_succ]
  have := rejected_card h
  have := card_sdiff_add_card_eq_card h.1
  omega

private theorem cover_choose (t : ℕ) (S : Finset ℕ) (h : S.card ≤ (t+1).choose 2) :
    ∃ B : Fin t → Finset ℕ, S ⊆ univ.biUnion B ∧ ∀ i, B i ⊆ S ∧ ThreeFree (B i) := by
  induction t generalizing S with
  | zero =>
    have he : S = ∅ := card_eq_zero.mp (by simpa using h)
    subst S
    exact ⟨Fin.elim0, empty_subset _, fun i => Fin.elim0 i⟩
  | succ t ih =>
    obtain ⟨A, hA⟩ := greedy_exists S
    have hrem : (S \ A).card ≤ (t+1).choose 2 := by
      by_cases hm : A.card ≤ t+1
      · exact (rejected_card hA).trans (Nat.choose_le_choose 2 hm)
      · rw [triangle_succ (t+1)] at h
        have := card_sdiff_add_card_eq_card hA.1
        omega
    obtain ⟨B, hcov, hB⟩ := ih (S \ A) hrem
    refine ⟨Fin.cases A B, ?_, ?_⟩
    · intro x hx
      by_cases hmem : x ∈ A
      · exact mem_biUnion.mpr ⟨0, mem_univ _, hmem⟩
      · obtain ⟨i, _, hi⟩ := mem_biUnion.mp (hcov (mem_sdiff.mpr ⟨hx,hmem⟩))
        exact mem_biUnion.mpr ⟨i.succ, mem_univ _, hi⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨hA.1, hA.2.1⟩
      · exact ⟨(hB j).1.trans sdiff_subset, (hB j).2⟩

/-- Empty classes are allowed, so at most t classes are used. -/
theorem cover {t : ℕ} (S : Finset ℕ) (h : S.card ≤ t*(t+1)/2) :
    ∃ B : Fin t → Finset ℕ, S ⊆ univ.biUnion B ∧ ∀ i, B i ⊆ S ∧ ThreeFree (B i) :=
  cover_choose t S ((triangle_eq t).symm ▸ h)

end TriangularGreedy


namespace SharpGreedy

private theorem reflected_power {j x : ℕ} (hx : x ∈ block j) :
    ∃ i : ℕ, 8 ^ i + x = 2 * 8 ^ j := by
  change x ∈ (Finset.range (j+1)).image (fun i => 2 * 8^j - 8^i) at hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hir := Finset.mem_range.mp hi
  have hij : i ≤ j := by omega
  have hpow : (8 : ℕ)^i ≤ 8^j := Nat.pow_le_pow_right (by decide) hij
  exact ⟨i, by omega⟩

/-- In a reflected block, two ordered points correspond to powers whose ratio is
at least eight. No third power can make the middle one their arithmetic mean. -/
theorem block_no_three {j x y z : ℕ} (hx : x ∈ block j) (hy : y ∈ block j)
    (hz : z ∈ block j) (hxy : x < y) (hmean : x + z = 2*y) : False := by
  obtain ⟨i, hi⟩ := reflected_power hx
  obtain ⟨k, hk⟩ := reflected_power hy
  obtain ⟨l, hl⟩ := reflected_power hz
  have hki : k < i := by
    by_contra! hle
    have hp : (8 : ℕ)^i ≤ 8^k := Nat.pow_le_pow_right (by decide) hle
    omega
  have hgap := pow_step hki
  have hpos : 0 < (8 : ℕ)^k := Nat.pow_pos (by decide)
  have hposl : 0 < (8 : ℕ)^l := Nat.pow_pos (by decide)
  omega

/-- For z in block j, all support points x ≤ z outside that block satisfy 4*x < 8^j. -/
theorem in_last_block {m j x z : ℕ} (hx : x ∈ support m) (hz : z ∈ block j)
    (hxz : x ≤ z) (hlarge : 8^j ≤ 4*x) : x ∈ block j := by
  change x ∈ (Finset.range m).biUnion block at hx
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
  rcases lt_trichotomy i j with hij | rfl | hji
  · obtain ⟨_, hu⟩ := mem_block_bounds hi
    have hgap := pow_step hij
    omega
  · exact hi
  · obtain ⟨hl, _⟩ := mem_block_bounds hi
    obtain ⟨_, hu⟩ := mem_block_bounds hz
    have hgap := pow_step hji
    omega

/-- The final three points of a putative four-term progression must all belong
to the last point's block: four times its second point already exceeds its last. -/
theorem support_four_free (m a d : ℕ) (hd : 0 < d) :
    ¬ (∀ i < 4, a + i*d ∈ support m) := by
  intro hap
  have h₁ : a + d ∈ support m := by simpa using hap 1 (by decide)
  have h₂ : a + 2*d ∈ support m := hap 2 (by decide)
  have h₃ : a + 3*d ∈ (Finset.range m).biUnion block := hap 3 (by decide)
  obtain ⟨j, _, hz⟩ := Finset.mem_biUnion.mp h₃
  have hlo := (mem_block_bounds hz).1
  have h₁' := in_last_block h₁ hz (by omega) (by omega)
  have h₂' := in_last_block h₂ hz (by omega) (by omega)
  exact block_no_three h₁' h₂' hz (by omega) (by omega)

end SharpGreedy


namespace SharpGreedy

open Finset

private theorem size_pow_mono : StrictMono (fun i : ℕ => (8 : ℕ) ^ i) :=
  pow_right_strictMono₀ (by decide : (1 : ℕ) < 8)

private theorem size_base_mem {i m : ℕ} (hi : i < m) : 8^i ∈ bases m :=
  mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩

theorem bases_card (m : ℕ) : (bases m).card = m := by
  rw [bases, card_image_of_injective _ size_pow_mono.injective, card_range]

theorem block_card (j : ℕ) : (block j).card = j + 1 := by
  have inj : Set.InjOn (fun i : ℕ => (2*8^j - 8^i : ℕ)) (range (j+1)) := by
    intro i hi k hk he
    have hi' := mem_range.mp hi
    have hk' := mem_range.mp hk
    have pi := size_pow_mono.monotone (show i ≤ j by omega)
    have pk := size_pow_mono.monotone (show k ≤ j by omega)
    change 8^i ≤ 8^j at pi
    change 8^k ≤ 8^j at pk
    change 2*8^j - 8^i = 2*8^j - 8^k at he
    apply size_pow_mono.injective
    change 8^i = 8^k
    omega
  rw [block, card_image_of_injOn inj, card_range]

private theorem size_block_disjoint {i j : ℕ} (h : i < j) :
    Disjoint (block i) (block j) := by
  apply disjoint_left.mpr
  intro x hi hj
  have upper := (mem_block_bounds hi).2
  have lower := (mem_block_bounds hj).1
  have gap := pow_step h
  omega

theorem support_card (m : ℕ) : (support m).card = m * (m+1) / 2 := by
  have disj : ((range m : Finset ℕ) : Set ℕ).PairwiseDisjoint block := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with hij | hji
    · exact size_block_disjoint hij
    · exact (size_block_disjoint hji).symm
  calc
    (support m).card = ∑ j ∈ range m, (j+1) := by
      rw [support, card_biUnion disj]
      simp only [block_card]
    _ = ∑ j ∈ range (m+1), j := by
      simpa using (sum_range_succ' (fun j : ℕ => j) m).symm
    _ = m * (m+1) / 2 := by rw [sum_range_id]; simp [Nat.mul_comm]

theorem bases_subset_support (m : ℕ) : bases m ⊆ support m := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  apply mem_biUnion.mpr
  refine ⟨i, hi, mem_image.mpr ⟨i, mem_range.mpr (by omega), ?_⟩⟩
  change 2*8^i - 8^i = 8^i
  omega

/-- Every non-base point completes a progression from two strictly earlier bases. -/
theorem predecessor_pair {m x : ℕ} (hx : x ∈ support m) (hn : x ∉ bases m) :
    ∃ a ∈ bases m, ∃ b ∈ bases m, a < b ∧ b < x ∧ x = 2*b - a := by
  obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
  obtain ⟨i, hi, he⟩ := mem_image.mp hxj
  change 2*8^j - 8^i = x at he
  have hjm := mem_range.mp hj
  have hij : i ≤ j := by have := mem_range.mp hi; omega
  have hb : 8^j ∈ bases m := size_base_mem hjm
  have hij' : i < j := by
    by_contra! hji
    have h : i = j := by omega
    subst i
    have e : x = 8^j := by omega
    exact hn (e.symm ▸ hb)
  have hab : (8 : ℕ)^i < 8^j := size_pow_mono hij'
  exact ⟨8^i, size_base_mem (lt_trans hij' hjm), 8^j, hb, hab, by omega, he.symm⟩

/-- Consecutive powers are already farther apart than the preceding base. -/
theorem bases_double_lt {m b c : ℕ} (hb : b ∈ bases m) (hc : c ∈ bases m) (hbc : b < c) :
    2*b < c := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp hb
  obtain ⟨k, _, rfl⟩ := mem_image.mp hc
  have hjk : j < k := size_pow_mono.lt_iff_lt.mp hbc
  have gap := pow_step hjk
  have pos : 0 < (8 : ℕ)^j := Nat.pow_pos (by decide)
  omega

theorem bases_three_free (m a d : ℕ) (hd : 0 < d) :
    ¬ ∀ i < 3, a + i*d ∈ bases m := by
  intro hall
  have hb : a+d ∈ bases m := by simpa using hall 1 (by decide)
  have hc : a+2*d ∈ bases m := hall 2 (by decide)
  have := bases_double_lt hb hc (by omega)
  omega

end SharpGreedy


namespace SharpGreedy

private theorem reflection_index {j x : ℕ} (hx : x ∈ block j) :
    ∃ i ≤ j, x + 8^i = 2*8^j := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hir := Finset.mem_range.mp hi
  have hij : i ≤ j := by omega
  have hp : (8 : ℕ)^i ≤ 8^j := Nat.pow_le_pow_right (by decide) hij
  exact ⟨i, hij, by omega⟩

/-- A three-term progression must end in the block of its middle point. Its
middle point is the base of that block, and the reflected point recovers its start. -/
theorem classify_triple {m a b c : ℕ} (ha : a ∈ support m) (hb : b ∈ support m)
    (hc : c ∈ support m) (hab : a < b) (hmean : a+c = 2*b) :
    ∃ i j : ℕ, i < j ∧ j < m ∧ a = 8^i ∧ b = 8^j ∧ c = 2*8^j-8^i := by
  obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp hc
  have hp := (mem_block_bounds hcj).1
  have hbj := in_last_block hb hcj (by omega) (by omega)
  have hsmall : 4*a < 8^j := by
    by_contra! hlarge
    exact block_no_three (in_last_block ha hcj (by omega) hlarge) hbj hcj hab hmean
  obtain ⟨v, hvj, hv⟩ := reflection_index hbj
  obtain ⟨i, hij, hi⟩ := reflection_index hcj
  have hpi : 0 < (8 : ℕ)^i := Nat.pow_pos (by decide)
  have hpj : 0 < (8 : ℕ)^j := Nat.pow_pos (by decide)
  have hv' : v = j := by
    by_contra hne
    have hgap := pow_step (show v < j by omega)
    omega
  subst v
  have hbase : b = 8^j := by omega
  have hfirst : a = 8^i := by omega
  have hlt : i < j := by
    by_contra! hge
    have he : i = j := by omega
    subst i
    omega
  exact ⟨i, j, hlt, Finset.mem_range.mp hj, hfirst, hbase, by omega⟩

private theorem base_in_support {i m : ℕ} (hi : i < m) : 8^i ∈ support m := by
  apply Finset.mem_biUnion.mpr
  refine ⟨i, Finset.mem_range.mpr hi, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩⟩
  change 2*8^i - 8^i = 8^i
  omega

theorem completion_mem_extra {i j m : ℕ} (hij : i < j) (hjm : j < m) :
    2*8^j-8^i ∈ support m \ bases m := by
  have hp : (8 : ℕ)^i < 8^j := Nat.pow_lt_pow_right (by decide) hij
  have hpj : 0 < (8 : ℕ)^j := Nat.pow_pos (by decide)
  have hblock : 2*8^j-8^i ∈ block j :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjm, hblock⟩, ?_⟩
  intro hbase
  obtain ⟨k, _, he⟩ := Finset.mem_image.mp hbase
  change 8^k = 2*8^j-8^i at he
  have hjk : j < k := by
    by_contra! hkj
    have hk : (8 : ℕ)^k ≤ 8^j := Nat.pow_le_pow_right (by decide) hkj
    omega
  have hgap := pow_step hjk
  have hu := (mem_block_bounds hblock).2
  omega

theorem triple_iff {m a b c : ℕ} :
    (a ∈ support m ∧ b ∈ support m ∧ c ∈ support m ∧ a < b ∧ a+c = 2*b) ↔
    ∃ i j : ℕ, i < j ∧ j < m ∧ a = 8^i ∧ b = 8^j ∧ c = 2*8^j-8^i := by
  constructor
  · rintro ⟨ha, hb, hc, hab, he⟩
    exact classify_triple ha hb hc hab he
  · rintro ⟨i, j, hij, hjm, rfl, rfl, rfl⟩
    have hp : (8 : ℕ)^i < 8^j := Nat.pow_lt_pow_right (by decide) hij
    have hpj : 0 < (8 : ℕ)^j := Nat.pow_pos (by decide)
    exact ⟨base_in_support (hij.trans hjm), base_in_support hjm,
      (Finset.mem_sdiff.mp (completion_mem_extra hij hjm)).1, hp, by omega⟩

theorem triple_base_membership {m a b c : ℕ} (ha : a ∈ support m) (hb : b ∈ support m)
    (hc : c ∈ support m) (hab : a < b) (hmean : a+c = 2*b) :
    a ∈ bases m ∧ b ∈ bases m ∧ c ∉ bases m := by
  obtain ⟨i, j, hij, hjm, rfl, rfl, rfl⟩ := classify_triple ha hb hc hab hmean
  exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (hij.trans hjm), rfl⟩,
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjm, rfl⟩,
    (Finset.mem_sdiff.mp (completion_mem_extra hij hjm)).2⟩

theorem support_step_iff {m a d : ℕ} :
    (0 < d ∧ ∀ k < 3, a + k*d ∈ support m) ↔
    ∃ i j : ℕ, i < j ∧ j < m ∧ a = 8^i ∧ d = 8^j-8^i := by
  constructor
  · rintro ⟨hd, h⟩
    have ha : a ∈ support m := by simpa using h 0 (by decide)
    have hb : a+d ∈ support m := by simpa using h 1 (by decide)
    obtain ⟨i,j,hij,hjm,hfirst,hsecond,_⟩ :=
      classify_triple ha hb (h 2 (by decide)) (by omega) (by omega)
    exact ⟨i,j,hij,hjm,hfirst,by omega⟩
  · rintro ⟨i,j,hij,hjm,rfl,rfl⟩
    have hpj : 0 < (8 : ℕ)^j := Nat.pow_pos (by decide)
    obtain ⟨ha,hb,hc,hlt,_⟩ := (triple_iff (m := m) (a := 8^i) (b := 8^j)
      (c := 2*8^j-8^i)).2 ⟨i,j,hij,hjm,rfl,rfl,rfl⟩
    refine ⟨by omega, ?_⟩
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · simpa using ha
    · rwa [show 8^i + 1*(8^j-8^i) = 8^j by omega]
    · rwa [show 8^i + 2*(8^j-8^i) = 2*8^j-8^i by omega]

theorem off_base_three_free (m a d : ℕ) (hd : 0 < d) :
    ¬ (∀ k < 3, a + k*d ∈ support m \ bases m) := by
  intro hap
  have ha : a ∈ support m \ bases m := by simpa using hap 0 (by decide)
  have hb : a+d ∈ support m \ bases m := by simpa using hap 1 (by decide)
  have hc := hap 2 (by decide)
  exact (Finset.mem_sdiff.mp ha).2 (triple_base_membership
    (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hc).1
    (by omega) (by omega)).1

end SharpGreedy


namespace SharpGreedy

open Finset TriangularGreedy

/-- Fix the least selected base. Every other selected base forces a distinct
    omitted point outside the bases. -/
theorem upper_of_completions {S B T : Finset ℕ} (ht : T ⊆ S) (hf : ThreeFree T)
    (hc : ∀ a ∈ B, ∀ b ∈ B, a < b → 2*b-a ∈ S \ B) :
    T.card ≤ (S \ B).card + 1 := by
  let D := T ∩ B
  let E := S \ B
  have hsplit : (T \ B).card + D.card = T.card := card_sdiff_add_card_inter T B
  have hbudget := card_sdiff_add_card_inter E T
  have hused : T \ B ⊆ E ∩ T := by
    intro x hx
    obtain ⟨hxT, hxB⟩ := mem_sdiff.mp hx
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨ht hxT, hxB⟩, hxT⟩
  have hsize := card_le_card hused
  change T.card ≤ E.card + 1
  by_cases hD : D.Nonempty
  · let a := D.min' hD
    have ha : a ∈ D := D.min'_mem hD
    have haT := (mem_inter.mp ha).1
    have haB := (mem_inter.mp ha).2
    have smaller {b : ℕ} (hb : b ∈ D.erase a) : a < b := D.min'_lt_of_mem_erase_min' hD hb
    have hmap : Set.MapsTo (fun b : ℕ => 2*b-a) (D.erase a) ((E \ T : Finset ℕ) : Set ℕ) := by
      intro b hb
      obtain ⟨hbT, hbB⟩ := mem_inter.mp (mem_of_mem_erase hb : b ∈ D)
      have hab := smaller hb
      refine mem_sdiff.mpr ⟨hc a haB b hbB hab, ?_⟩
      intro hbad
      exact hf a haT b hbT (2*b-a) hbad hab (by omega) (by omega)
    have hinj : Set.InjOn (fun b : ℕ => 2*b-a) (D.erase a) := by
      intro b hb c hc he
      have hab := smaller hb
      have hac := smaller hc
      change 2*b-a = 2*c-a at he
      omega
    have hmissing : (D.erase a).card ≤ (E \ T).card := card_le_card_of_injOn _ hmap hinj
    have hremove := card_erase_add_one ha
    omega
  · have hzero : D.card = 0 := by rw [not_nonempty_iff_eq_empty.mp hD, card_empty]
    omega

/-- If a progression always uses two bases, all non-bases and any single
    base form a progression-free set. -/
theorem single_base_lower {S B : Finset ℕ} (hBS : B ⊆ S) {q : ℕ} (hq : q ∈ B)
    (htriple : ∀ {a b c : ℕ}, a ∈ S → b ∈ S → c ∈ S → a < b → a+c = 2*b →
      a ∈ B ∧ b ∈ B) :
    insert q (S \ B) ⊆ S ∧ ThreeFree (insert q (S \ B)) ∧
      (insert q (S \ B)).card = (S \ B).card + 1 := by
  have hs : insert q (S \ B) ⊆ S := insert_subset (hBS hq) sdiff_subset
  have eq_base {x : ℕ} (hx : x ∈ insert q (S \ B)) (hb : x ∈ B) : x = q := by
    rcases mem_insert.mp hx with he | hn
    · exact he
    · exact ((mem_sdiff.mp hn).2 hb).elim
  refine ⟨hs, ?_, card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 hq)⟩
  intro a ha b hb c hc hab _ he
  obtain ⟨haB, hbB⟩ := htriple (hs ha) (hs hb) (hs hc) hab he
  exact hab.ne ((eq_base ha haB).trans (eq_base hb hbB).symm)

theorem extras_card (m : ℕ) : (support m \ bases m).card = m.choose 2 := by
  have h := card_sdiff_add_card_eq_card (bases_subset_support m)
  rw [bases_card, support_card, ← triangle_eq, triangle_succ] at h
  omega

theorem exact_three_maximum {m : ℕ} (hm : 0 < m) :
    ∃ W ⊆ support m, ThreeFree W ∧ W.card = m.choose 2 + 1 ∧
      ∀ T ⊆ support m, ThreeFree T → T.card ≤ m.choose 2 + 1 := by
  have hbase : 1 ∈ bases m := mem_image.mpr ⟨0, mem_range.mpr hm, by simp⟩
  obtain ⟨hsub, hfree, hcard⟩ := single_base_lower (bases_subset_support m) hbase
    (fun ha hb hc hab he => ⟨(triple_base_membership ha hb hc hab he).1,
      (triple_base_membership ha hb hc hab he).2.1⟩)
  rw [extras_card] at hcard
  refine ⟨_, hsub, hfree, hcard, ?_⟩
  intro T ht hf
  rw [← extras_card]
  apply upper_of_completions ht hf
  intro a ha b hb hab
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  have hij : i < j := (pow_right_strictMono₀ (by decide : 1 < (8:ℕ))).lt_iff_lt.mp hab
  exact completion_mem_extra hij (mem_range.mp hj)

end SharpGreedy


namespace SharpGreedy

theorem greedy_bases (m : ℕ) : TriangularGreedy.Greedy (support m) (bases m) := by
  refine ⟨bases_subset_support m, ?_, ?_⟩
  · intro a ha b hb x hx hab hbx hxEq
    have := bases_double_lt hb hx hbx
    omega
  · intro x hx hn
    obtain ⟨a,ha,b,hb,hab,hbx,he⟩ := predecessor_pair hx hn
    exact ⟨a,ha,b,hb,hab,hbx,by omega⟩

theorem actual_four_free (m : ℕ) : (support m : Set ℕ).IsAPOfLengthFree (4 : ℕ) :=
  OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
    (fun ⟨a,d,hd,h⟩ => support_four_free m a d hd h)

theorem actual_three_free {T : Finset ℕ} (hT : TriangularGreedy.ThreeFree T) :
    (T : Set ℕ).IsAPOfLengthFree (3 : ℕ) := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
  rintro ⟨a,d,hd,H⟩
  have ha : a ∈ T := by simpa using H 0 (by decide)
  have hb : a+d ∈ T := by simpa using H 1 (by decide)
  have hc : a+2*d ∈ T := H 2 (by decide)
  exact hT a ha _ hb _ hc (by omega) (by omega) (by omega)

/-- Even on a four-term-free support, increasing greedy has no constant-factor
approximation guarantee for the largest three-term-free subset. -/
theorem arbitrarily_bad (q : ℕ) :
    ∃ S B W : Finset ℕ, (S : Set ℕ).IsAPOfLengthFree (4 : ℕ) ∧
      TriangularGreedy.Greedy S B ∧ W ⊆ S ∧
      (W : Set ℕ).IsAPOfLengthFree (3 : ℕ) ∧ q * B.card < W.card := by
  let m := 2*q+3
  obtain ⟨W,hW,hf,hw,_⟩ := exact_three_maximum (m := m) (by dsimp [m]; omega)
  refine ⟨support m,bases m,W,actual_four_free m,greedy_bases m,hW,actual_three_free hf,?_⟩
  rw [bases_card,hw,Nat.choose_two_right]
  have h : q*m ≤ m*(m-1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have h2 : 2*q ≤ m-1 := by dsimp [m]; omega
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left m h2
  omega

end SharpGreedy

namespace DoubleGreedy
open Finset

def double (N : ℕ) (S : Finset ℕ) : Finset ℕ := S ∪ S.image (fun x => 2*N+x)

theorem lower_in {N : ℕ} {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : x ∈ double N S :=
  mem_union_left _ hx

theorem upper_in {N : ℕ} {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : 2*N+x ∈ double N S :=
  mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩)

theorem location {N x : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N) (hx : x ∈ double N S) :
    (1 ≤ x ∧ x ≤ N) ∨ (2*N < x ∧ x ≤ 3*N) := by
  rcases mem_union.mp hx with hx | h
  · exact Or.inl (mem_Icc.mp (hS hx))
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    have := mem_Icc.mp (hS hy)
    right
    omega

theorem side_triple {N a b c : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (ha : a ∈ double N S) (hb : b ∈ double N S) (hc : c ∈ double N S)
    (hab : a<b) (he : a+c=2*b) : (a≤N ↔ b≤N) ∧ (b≤N ↔ c≤N) := by
  rcases location hS ha with H | H <;> rcases location hS hb with J | J <;>
    rcases location hS hc with K | K <;> omega

theorem low_mem {N x : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hx : x ∈ double N S) (hl : x ≤ N) : x ∈ S := by
  rcases mem_union.mp hx with h | h
  · exact h
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    have := mem_Icc.mp (hS hy)
    omega

theorem high_mem {N x : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hx : x ∈ double N S) (hh : ¬x ≤ N) : x-2*N ∈ S ∧ 2*N<x := by
  rcases mem_union.mp hx with h | h
  · have := mem_Icc.mp (hS h)
    omega
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    have := mem_Icc.mp (hS hy)
    exact ⟨by simpa using hy,by omega⟩

theorem card_double {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N) : (double N S).card=2*S.card := by
  have hd : Disjoint S (S.image fun x => 2*N+x) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz'
    have := mem_Icc.mp (hS hz)
    have := mem_Icc.mp (hS hy)
    omega
  rw [double,card_union_of_disjoint hd,card_image_of_injective _ (fun a b e => Nat.add_left_cancel e)]
  omega

theorem double_subset {N : ℕ} {S T : Finset ℕ} (h : S ⊆ T) : double N S ⊆ double N T := by
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · exact lower_in (h hx)
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact upper_in (h hz)

theorem double_three {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N) (hf : TriangularGreedy.ThreeFree S) :
    TriangularGreedy.ThreeFree (double N S) := by
  intro a ha b hb c hc hab hbc he
  have ⟨h₁,h₂⟩ := side_triple hS ha hb hc hab he
  by_cases h : a ≤ N
  · exact hf _ (low_mem hS ha h) _ (low_mem hS hb (h₁.mp h)) _
      (low_mem hS hc (h₂.mp (h₁.mp h))) hab hbc he
  · obtain ⟨ha',hA⟩ := high_mem hS ha h
    obtain ⟨hb',hB⟩ := high_mem hS hb (by omega)
    obtain ⟨hc',hC⟩ := high_mem hS hc (by omega)
    exact hf _ ha' _ hb' _ hc' (by omega) (by omega) (by omega)

end DoubleGreedy

namespace DoubleGreedy

/-- Two translated copies separated by a whole interval preserve four-freeness. -/
lemma double_four {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (h4 : (S : Set ℕ).IsAPOfLengthFree (4 : ℕ)) :
    ((double N S : Finset ℕ) : Set ℕ).IsAPOfLengthFree (4 : ℕ) := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
  rintro ⟨a, d, hd, h⟩
  have ha : a ∈ double N S := by simpa using h 0 (by decide)
  have hb : a + d ∈ double N S := by simpa using h 1 (by decide)
  have hc := h 2 (by decide)
  have he := h 3 (by decide)
  have s₁ := side_triple hS ha hb hc (by omega) (by omega)
  have s₂ := side_triple hS hb hc he (by omega) (by omega)
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide) h4
  by_cases hl : a ≤ N
  · have hlast := s₂.2.mp (s₁.2.mp (s₁.1.mp hl))
    refine ⟨a, d, hd, ?_⟩
    intro i hi
    have hbound : i * d ≤ 3 * d := Nat.mul_le_mul_right d (by omega)
    exact low_mem hS (h i hi) (by omega)
  · have hstart := (high_mem hS ha hl).2
    refine ⟨a - 2 * N, d, hd, ?_⟩
    intro i hi
    have hshift := (high_mem hS (h i hi) (by omega)).1
    rwa [show a - 2 * N + i * d = (a + i * d) - 2 * N by omega]

end DoubleGreedy

namespace DoubleGreedy

open Finset

def Example (q N : ℕ) (S B W : Finset ℕ) : Prop :=
  S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree (4 : ℕ) ∧ TriangularGreedy.Greedy S B ∧
  W ⊆ S ∧ TriangularGreedy.ThreeFree W ∧ q*B.card<W.card

theorem double_greedy {N : ℕ} {S B : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hB : TriangularGreedy.Greedy S B) : TriangularGreedy.Greedy (double N S) (double N B) := by
  refine ⟨double_subset hB.1, double_three (hB.1.trans hS) hB.2.1, ?_⟩
  intro x hx hn
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨a,ha,b,hb,hab,hbx,he⟩ := hB.2.2 x hx (fun h => hn (lower_in h))
    exact ⟨a,lower_in ha,b,lower_in hb,hab,hbx,he⟩
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,b,hb,hab,hby,he⟩ := hB.2.2 y hy (fun h => hn (upper_in h))
    exact ⟨2*N+a,upper_in ha,2*N+b,upper_in hb,by omega,by omega,by omega⟩

theorem double_example {q N : ℕ} {S B W : Finset ℕ} (h : Example q N S B W) :
    Example q (3*N) (double N S) (double N B) (double N W) := by
  obtain ⟨hS,h4,hB,hW,h3,hq⟩ := h
  refine ⟨?_,double_four hS h4,double_greedy hS hB,double_subset hW,double_three (hW.trans hS) h3,?_⟩
  · intro x hx
    apply mem_Icc.mpr
    rcases location hS hx with a | a <;> omega
  · rw [card_double (hB.1.trans hS),card_double (hW.trans hS)]
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left hq (by decide : 0<2)

end DoubleGreedy

namespace DoubleGreedy

/-- Iterating the separated two-copy construction preserves the ratio of the
    witness's size to the greedy output's size. -/
theorem iterated_example {q N : ℕ} {S B W : Finset ℕ} (h : Example q N S B W) (t : ℕ) :
    ∃ X Y Z : Finset ℕ, Example q (3^t*N) X Y Z ∧ X.card = 2^t*S.card := by
  induction t with
  | zero => exact ⟨S, B, W, by simpa using h, by simp⟩
  | succ t ih =>
    obtain ⟨X, Y, Z, hx, hsize⟩ := ih
    refine ⟨double (3^t*N) X, double (3^t*N) Y, double (3^t*N) Z, ?_, ?_⟩
    · simpa only [pow_succ', Nat.mul_assoc] using double_example hx
    · rw [card_double hx.1, hsize, pow_succ', Nat.mul_assoc]

/-- Three doublings increase the square of the size by a factor of 64 and
    the ambient interval by only 27. -/
theorem densify {q N : ℕ} {S B W : Finset ℕ} (h : Example q N S B W) :
    ∃ (M : ℕ) (X Y Z : Finset ℕ), Example q M X Y Z ∧ M < X.card^2 := by
  have hpos : 1 ≤ S.card := by
    obtain ⟨_, _, _, hWS, _, hratio⟩ := h
    have := Finset.card_le_card hWS
    omega
  obtain ⟨X, Y, Z, hX, hsize⟩ := iterated_example h (3*N)
  refine ⟨_, X, Y, Z, hX, ?_⟩
  have hdom : 8^N ≤ 8^N*S.card := by simpa using Nat.mul_le_mul_left (8^N) hpos
  rw [hsize, pow_mul, pow_mul]
  change 27^N*N < (8^N*S.card)^2
  calc
    27^N*N < 27^N*2^N := Nat.mul_lt_mul_of_pos_left N.lt_two_pow_self (by positivity)
    _ = (27*2)^N := (mul_pow _ _ _).symm
    _ ≤ 64^N := Nat.pow_le_pow_left (by decide) _
    _ = (8^N)^2 := by rw [sq, ← mul_pow]; norm_num
    _ ≤ (8^N*S.card)^2 := Nat.pow_le_pow_left hdom _

private theorem support_interval (m : ℕ) :
    SharpGreedy.support m ⊆ Finset.Icc 1 (2*8^m) := by
  intro x hx
  obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hlo, hhi⟩ := SharpGreedy.mem_block_bounds hxj
  have hjm := Finset.mem_range.mp hj
  have hp : (8 : ℕ)^j ≤ 8^m := Nat.pow_le_pow_right (by decide) hjm.le
  have hpos : 0 < (8 : ℕ)^j := Nat.pow_pos (by decide)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Increasing greedy can have arbitrarily poor approximation ratio even
    on a four-free support larger than the square root of its interval. -/
theorem dense_arbitrarily_bad (q : ℕ) :
    ∃ (N : ℕ) (S B W : Finset ℕ), Example q N S B W ∧ N < S.card^2 := by
  let m := 2*q+3
  have hm : 0 < m := by dsimp [m]; omega
  obtain ⟨W, hWS, hfree, hcard, _⟩ := SharpGreedy.exact_three_maximum hm
  apply densify (N := 2*8^m) (S := SharpGreedy.support m) (B := SharpGreedy.bases m) (W := W)
  refine ⟨support_interval m, SharpGreedy.actual_four_free m, SharpGreedy.greedy_bases m,
    hWS, hfree, ?_⟩
  rw [SharpGreedy.bases_card, hcard, Nat.choose_two_right]
  have hmul : q*m ≤ m*(m-1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    have h₂ : 2*q ≤ m-1 := by dsimp [m]; omega
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_left m h₂
  omega

end DoubleGreedy

#print axioms TriangularGreedy.greedy_unique
#print axioms TriangularGreedy.greedy_size
#print axioms TriangularGreedy.cover
#print axioms SharpGreedy.support_card
#print axioms SharpGreedy.support_four_free
#print axioms SharpGreedy.triple_iff
#print axioms SharpGreedy.exact_three_maximum
#print axioms SharpGreedy.arbitrarily_bad
#print axioms DoubleGreedy.card_double
#print axioms DoubleGreedy.side_triple
#print axioms DoubleGreedy.double_four
#print axioms DoubleGreedy.double_greedy
#print axioms DoubleGreedy.double_example
#print axioms DoubleGreedy.iterated_example
#print axioms DoubleGreedy.densify
#print axioms DoubleGreedy.dense_arbitrarily_bad
