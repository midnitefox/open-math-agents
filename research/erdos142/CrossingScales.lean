import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import GreedyCyclic
import GreedyProduct
import Mathlib.Combinatorics.Additive.Corner.Roth
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

/-! First dyadic crossings for interval three-term progression-free sets. The product and cyclic digit bounds combine density estimates across thresholds. The finite Behrend construction gives an explicit quadratic lower bound on their logarithmic locations. See also the earlier proposed coarse Behrend bridge by @MechaNuggan, desk note #198582. The finite witnesses below also give quantitative lower bounds without relying on the published upper bound at 120. -/

namespace DyadicCross

open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2

/-- Relate Mathlib's midpoint convention to the project's positive-step convention. -/
theorem free_iff {S : Finset ℕ} :
    (S : Set ℕ).IsAPOfLengthFree (3 : ℕ) ↔ ThreeAPFree (S : Set ℕ) := by
  constructor
  · intro hf
    have bad {a b c : ℕ} (ha : a∈S) (hb : b∈S) (hc : c∈S)
        (hab : a<b) (he : a+c=b+b) : False := by
      apply no_positive_step (by decide : 1<3) hf
      refine ⟨a,b-a,by omega,?_⟩
      intro i hi
      rcases (by omega : i=0 ∨ i=1 ∨ i=2) with h | h | h
      · subst i; simpa using ha
      · subst i; rwa [show a+1*(b-a)=b by omega]
      · subst i; rwa [show a+2*(b-a)=c by omega]
    intro a ha b hb c hc he
    rcases lt_trichotomy a b with hab | hab | hab
    · exact (bad ha hb hc hab he).elim
    · exact hab
    · exact (bad hc hb ha (by omega) (by omega)).elim
  · intro hf
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
    rintro ⟨a,d,hd,h⟩
    have ha : a∈S := by simpa using h 0 (by decide)
    have hb : a+d∈S := by simpa using h 1 (by decide)
    have hc := h 2 (by decide)
    have := hf ha hb hc (by omega)
    omega

/-- The two interval conventions have the same extremal cardinality. -/
theorem r3_eq_roth (n : ℕ) : r 3 n = rothNumberNat n := by
  have hi : Icc 1 n = Ico 1 (n+1) := by ext x; simp
  have eq : addRothNumber (Icc 1 n) = rothNumberNat n := by
    rw [hi,addRothNumber_Ico]; simp
  rw [← eq]
  apply le_antisymm
  · obtain ⟨A,hA,hfree,hcard⟩ := extremizer (by decide : 1<3) n
    rw [← hcard]
    exact (free_iff.mp hfree).le_addRothNumber hA
  · obtain ⟨A,hA,hcard,hfree⟩ := addRothNumber_spec (Icc 1 n)
    rw [← hcard]
    exact card_le_maxCard hA (free_iff.mpr hfree)

private theorem to_ordered {A : Finset ℕ} (hf : ThreeAPFree (A : Set ℕ)) :
    TriangularGreedy.ThreeFree A := by
  intro a ha b hb c hc hab _ he
  have := hf ha hb hc (by omega)
  omega

private theorem from_ordered {A : Finset ℕ} (hf : TriangularGreedy.ThreeFree A) :
    ThreeAPFree (A : Set ℕ) := by
  intro a ha b hb c hc he
  rcases lt_trichotomy a b with hh | h | hh
  · exact (hf _ ha _ hb _ hc hh (by omega) (by omega)).elim
  · exact h
  · exact (hf _ hc _ hb _ ha (by omega) hh (by omega)).elim

/-- Place the short interval in the low digits and leave room for a sum of two digits. -/
theorem product_bound (L u : ℕ) : r 3 L * r 3 u ≤ r 3 (2*L*u) := by
  simp only [r3_eq_roth]
  obtain ⟨A,hA,hca,hfa⟩ := rothNumberNat_spec L
  obtain ⟨B,hB,hcb,hfb⟩ := rothNumberNat_spec u
  let P := GreedyProduct.pack (2*L) B A
  have small (a) (h : a∈A) : 2*a<2*L := by have := mem_range.mp (hA h); omega
  have hP : ThreeAPFree (P : Set ℕ) :=
    from_ordered (GreedyProduct.pack_three small (to_ordered hfb) (to_ordered hfa))
  apply ThreeAPFree.le_rothNumberNat P hP
  · intro x hx
    obtain ⟨b,hb,a,ha,rfl⟩ := GreedyProduct.mem_pack.mp hx
    have ha' := mem_range.mp (hA ha)
    calc
      2*L*b+a < 2*L*b+2*L := by omega
      _ = (2*L)*(b+1) := (Nat.mul_succ _ _).symm
      _ ≤ 2*L*u := Nat.mul_le_mul_left _ (mem_range.mp (hB hb))
  · change (GreedyProduct.pack (2*L) B A).card = _
    rw [GreedyProduct.card_pack small,hca,hcb,Nat.mul_comm]

/-- The first positive scale meeting a dyadic density threshold. -/
def First (m n : ℕ) := 0<n ∧ 2^m*r 3 n=n ∧ ∀ j, 0<j → j<n → j<2^m*r 3 j

theorem first_mono {s h v x : ℕ} (hs : First s v) (hh : First h x) (hsh : s≤h) : v≤x := by
  by_contra! hx
  have le := Nat.mul_le_mul_right (r 3 x) (Nat.pow_le_pow_right (by decide : 0<2) hsh)
  have := hs.2.2 x hh.1 hx
  have := hh.2.1
  omega

/-- Multiplying the density denominators yields a multiplicative lower bound on
the locations themselves, with one extra bit for the carry-free radix. -/
theorem crossing_product {m s a b x : ℕ} (hm : First m a) (hs : First s b)
    (hh : First (m+s+1) x) : 2*b*a ≤ x := by
  let q := 2*b
  have hqpos : 0<q := by dsimp [q]; have := hs.1; omega
  have hpow : 2^(m+s+1) = 2 * 2^s * 2^m := by rw [pow_succ, pow_add]; ring
  have hfac : 2^(m+s+1) = (2*2^s)*2^m := hpow
  have hb := first_mono hs hh (by omega)
  have hr : r 3 b ≤ r 3 x := maxCard_monotone 3 hb
  have h2b : 2*b ≤ x := calc
    2*b = 2*(2^s*r 3 b) := congrArg (2*·) hs.2.1.symm
    _ = (2*2^s)*r 3 b := by ring
    _ ≤ (2*2^s)*r 3 x := Nat.mul_le_mul_left _ hr
    _ ≤ 2^(m+s+1)*r 3 x := by
      rw [hfac]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
    _ = x := hh.2.1
  let u := x / q
  have hu : 0<u := (Nat.le_div_iff_mul_le hqpos).2 (by simpa [q] using h2b)
  have hfit : q*u ≤ x := by simpa [u,Nat.mul_comm] using Nat.div_mul_le_self x q
  by_contra! hsmall
  have huA : u<a := by
    by_contra! h
    have := Nat.mul_le_mul_left q h
    dsimp [q] at *; omega
  have hpre := hm.2.2 u hu huA
  have hp : r 3 b * r 3 u ≤ r 3 x :=
    (product_bound b u).trans (maxCard_monotone 3 hfit)
  have hout : q*(u+1) ≤ x := calc
    q*(u+1) ≤ q*(2^m*r 3 u) := Nat.mul_le_mul_left _ hpre
    _ = (2*(2^s*r 3 b))*(2^m*r 3 u) := congrArg (fun z => (2*z)*(2^m*r 3 u)) hs.2.1.symm
    _ = 2^(m+s+1)*(r 3 b*r 3 u) := by rw [hpow]; ring
    _ ≤ 2^(m+s+1)*r 3 x := Nat.mul_le_mul_left _ hp
    _ = x := hh.2.1
  have hupp : x < (u+1)*q := Nat.lt_mul_of_div_lt (show x/q<u+1 by dsimp [u]; omega) hqpos
  rw [Nat.mul_comm q (u+1)] at hout
  omega

end DyadicCross

namespace DyadicCross

open Erdos142

/-- Roth's density estimate eventually crosses every fixed dyadic threshold. -/
private theorem below_threshold (m : ℕ) : ∃ j : ℕ, 0 < j ∧ 2^m * r 3 j ≤ j := by
  have hp : (0 : ℝ) < (2 : ℝ)^m := by positivity
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    (rothNumberNat_isLittleO_id.bound (inv_pos.mpr hp))
  have hr : (rothNumberNat (N+1) : ℝ) ≤ ((N+1 : ℕ) : ℝ) / (2 : ℝ)^m := by
    simpa only [RCLike.norm_natCast, div_eq_inv_mul] using hN (N+1) (by omega)
  have hmul := (le_div_iff₀ hp).mp hr
  refine ⟨N+1, by omega, ?_⟩
  rw [r3_eq_roth, Nat.mul_comm]
  exact_mod_cast hmul

theorem first_unique {m n j : ℕ} (hn : First m n) (hj : First m j) : n = j := by
  rcases lt_trichotomy n j with h | h | h
  · exact ((hj.2.2 n hn.1 h).ne hn.2.1.symm).elim
  · exact h
  · exact ((hn.2.2 j hj.1 h).ne hj.2.1.symm).elim

theorem first_exists_unique (m : ℕ) : ∃! n : ℕ, First m n := by
  classical
  have hex := below_threshold m
  let n := Nat.find hex
  obtain ⟨hn,hle⟩ : 0<n ∧ 2^m * r 3 n ≤ n := Nat.find_spec hex
  have hsmall (j : ℕ) (hj : 0<j) (hlt : j<n) : j < 2^m * r 3 j :=
    lt_of_not_ge fun h => Nat.find_min hex hlt ⟨hj,h⟩
  have hmono : Monotone (r 3) := by
    intro a b hab
    simpa only [r3_eq_roth] using rothNumberNat.mono hab
  have he : 2^m * r 3 n = n := by
    apply le_antisymm hle
    by_cases h : 1<n
    · have prev : n-1 < 2^m * r 3 n := (hsmall (n-1) (by omega) (by omega)).trans_le
        (Nat.mul_le_mul_left _ (hmono (Nat.sub_le n 1)))
      simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1≤n by omega)]
        using Nat.succ_le_of_lt prev
    · have h1 : r 3 1 = 1 := by simp [r3_eq_roth, rothNumberNat_def]
      have hpos : 1 ≤ r 3 n := h1 ▸ hmono (show 1 ≤ n by omega)
      exact (show n ≤ 1 by omega).trans (Nat.mul_pos (Nat.pow_pos (by decide)) hpos)
  have hf : First m n := ⟨hn,he,hsmall⟩
  exact ⟨n,hf,fun j hj => first_unique hj hf⟩

noncomputable def scale (m : ℕ) : ℕ := (first_exists_unique m).exists.choose

theorem scale_first (m : ℕ) : First m (scale m) := (first_exists_unique m).exists.choose_spec

end DyadicCross

/- Exact certificates for the first positive dyadic threshold. The numerical
values were reported by @ChristFollower873461 in desk note #201581 and
independently by @edklinger in #201769. -/

namespace DyadicCross

open Erdos142 Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

private theorem upper_finite {k N t : ℕ} (hk : 1 < k)
    (check : ∀ U ∈ (Icc 1 N).powersetCard (t+1), ∃ a ∈ Icc 1 N,
      ∃ d ∈ Icc 1 (N/(k-1)), ∀ i ∈ range k, a+i*d ∈ U) : r k N ≤ t := by
  obtain ⟨S,hS,hf,hcard⟩ := extremizer hk N
  by_contra! hbad
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq (s := S) (n := t+1) (by omega)
  obtain ⟨a,_,d,hd,h⟩ := check U (mem_powersetCard.mpr ⟨hU.trans hS,hu⟩)
  exact no_positive_step hk hf ⟨a,d,(mem_Icc.mp hd).1,fun i hi => hU (h i (mem_range.mpr hi))⟩

private theorem free_finite {k N : ℕ} (hk : 1 < k) (S : Finset ℕ) (hS : S ⊆ Icc 1 N)
    (check : ¬ ∃ a ∈ S, ∃ d ∈ Icc 1 N, ∀ i ∈ range k, a+i*d ∈ S) :
    (S : Set ℕ).IsAPOfLengthFree k := by
  apply free_of_noAP hk
  rintro ⟨a,d,hd,h⟩
  have ha : a ∈ S := by simpa using h 0 (by omega)
  have hb : a+d ∈ S := by simpa using h 1 hk
  have hle := (mem_Icc.mp (hS hb)).2
  exact check ⟨a,ha,d,mem_Icc.mpr ⟨hd,by omega⟩,fun i hi => h i (mem_range.mp hi)⟩

private def smallWitness : Finset ℕ := {1,2,4,5}

private theorem smallWitness_free : (smallWitness : Set ℕ).IsAPOfLengthFree (3 : ℕ) :=
  free_finite (N := 8) (by decide) _ (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem r3_eight : r 3 8 = 4 := by
  refine le_antisymm (upper_finite (by decide) (by decide)) ?_
  exact (show 4 ≤ smallWitness.card by decide).trans
    (card_le_maxCard (N := 8) (by decide) smallWitness_free)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem r4_eight : r 4 8 = 6 := by
  let S : Finset ℕ := {1,2,3,6,7,8}
  have hs : S ⊆ Icc 1 8 := by decide
  refine le_antisymm (upper_finite (by decide) (by decide)) ?_
  exact (show 6 ≤ S.card by decide).trans (card_le_maxCard hs
    (free_finite (by decide) S hs (by decide)))

theorem first_eight : First 1 8 := by
  refine ⟨by decide, by norm_num [r3_eight], ?_⟩
  intro j hj hsmall
  have bounds : ∀ i ∈ Icc 1 7, i < 2*((Icc 1 i) ∩ smallWitness).card := by decide
  have hj' := bounds j (mem_Icc.mpr ⟨by omega,by omega⟩)
  have hf : (((Icc 1 j) ∩ smallWitness : Finset ℕ) : Set ℕ).IsAPOfLengthFree (3 : ℕ) := by
    intro U hU
    apply smallWitness_free U
    intro x hx
    exact (mem_inter.mp (hU hx)).2
  have hc : ((Icc 1 j) ∩ smallWitness).card ≤ r 3 j := card_le_maxCard inter_subset_left hf
  exact hj'.trans_le (Nat.mul_le_mul_left _ hc)

theorem scale_one : scale 1 = 8 := first_unique (scale_first 1) first_eight

/-- Any constant in the first-crossing density comparison already obeys this
bound at m = 1, independently of the behavior at subsequent thresholds. -/
theorem constant_at_one {θ C : ℝ}
    (h : ∀ m n : ℕ, First m n → (r 4 n : ℝ) ≤ C*n*((1 : ℝ)/2^m)^θ) :
    (3:ℝ)/4 * 2^θ ≤ C := by
  have hp : 0 < (2:ℝ)^θ := Real.rpow_pos_of_pos (by norm_num) _
  have ha : (6:ℝ) ≤ C*8 / (2:ℝ)^θ := by
    simpa only [r4_eight, Nat.cast_ofNat, pow_one, one_div, div_eq_mul_inv, one_mul,
      Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2)] using h 1 8 first_eight
  have hb := (le_div_iff₀ hp).mp ha
  linarith

end DyadicCross

/- The lower witnesses are translated windows of Fausto A. C. Cariboni's
    representatives at 85, 104 and 115 in the OEIS A003002 attachment:
    https://oeis.org/A003002/a003002.txt . The upper bound at 120 remains a
    hypothesis in the last theorem. -/

namespace QuarterCrossing

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R2
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

private def points (N mask : ℕ) := (Finset.Icc 1 N).filter (fun x => mask.testBit x)
private def overlap (mask d : ℕ) := mask &&& (mask >>> d) &&& (mask >>> (2*d))

private theorem lower_of_bits {N mask k : ℕ} (hc : (points N mask).card = k)
    (checks : ∀ d ∈ Finset.Icc 1 (N/2), overlap mask d = 0) : k ≤ r 3 N := by
  rw [← hc]
  apply card_le_maxCard (Finset.filter_subset _ _)
  apply free_of_noAP (by decide : 1 < 3)
  rintro ⟨a,d,hd,hm⟩
  have h0 := hm 0 (by decide)
  rw [Nat.zero_mul, Nat.add_zero] at h0
  have h1 := hm 1 (by decide)
  rw [Nat.one_mul] at h1
  have h2 : a+2*d ∈ points N mask := hm 2 (by decide)
  have a0 := (Finset.mem_filter.mp h0).2
  have a1 := (Finset.mem_filter.mp h1).2
  have a2 := (Finset.mem_filter.mp h2).2
  have hN := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).2
  have hz := checks d (Finset.mem_Icc.mpr ⟨hd,by omega⟩)
  have hb : (overlap mask d).testBit a = false := by rw [hz, Nat.zero_testBit]
  have b1 : mask.testBit (d+a) = true := by simpa only [Nat.add_comm d a] using a1
  have b2 : mask.testBit (2*d+a) = true := by simpa only [Nat.add_comm (2*d) a] using a2
  simp [overlap,Nat.testBit_and,Nat.testBit_shiftRight,a0,b1,b2] at hb

/-- Entries give (interval length, cardinality, translated mask). Bit x means site x. -/
private def windows : Finset (ℕ × ℕ × ℕ) := {
  (1,1,0x2), (4,3,0x1a), (11,6,0xb1a), (24,10,0x18d08a6),
  (39,14,0x8a65014ca2), (56,16,0x18d08a6000042c6),
  (60,18,0x1634229800010b1a), (70,19,0x684530000216340066),
  (75,21,0xc684530000216340066), (83,23,0xc6845300002163400660a),
  (85,24,0x2c6845300002163400660a), (96,26,0x14ca0299440000008a65014ca),
  (104,28,0x114ca0299440000008a65014ca2), (112,29,0x1908a213211400001440cc08a2066),
  (115,30,0x9908a213211400001440cc08a2066) }

set_option maxRecDepth 8192 in
private theorem checked : ∀ w ∈ windows, (points w.1 w.2.2).card = w.2.1 ∧
    ∀ d ∈ Finset.Icc 1 (w.1/2), overlap w.2.2 d = 0 := by decide

set_option maxRecDepth 8192 in
private theorem covered : ∀ j ∈ Finset.Icc 1 119, ∃ w ∈ windows,
    w.1 ≤ j ∧ j < 4*w.2.1 := by decide

/-- All positive interval lengths before 120 have strictly greater than quarter density. -/
theorem before_quarter (j : ℕ) (hj : 0 < j) (h119 : j ≤ 119) : j < 4*r 3 j := by
  obtain ⟨w, hw, hlen, hsize⟩ := covered j (Finset.mem_Icc.mpr ⟨hj,h119⟩)
  obtain ⟨hc, hf⟩ := checked w hw
  have hlow := lower_of_bits hc hf
  have hmono : r 3 w.1 ≤ r 3 j := maxCard_monotone 3 hlen
  omega

theorem lower_at_120 : 30 ≤ r 3 120 := by
  have h := before_quarter 119 (by decide) (by decide)
  have hmono : r 3 119 ≤ r 3 120 := maxCard_monotone 3 (by decide)
  omega

/-- Conditional identification of the first quarter-density crossing. -/
theorem first_quarter_iff_of_upper (hu : r 3 120 ≤ 30) (n : ℕ) :
    (0 < n ∧ 4*r 3 n = n ∧ (∀ j, 0 < j → j < n → j < 4*r 3 j)) ↔ n = 120 := by
  have h120 := lower_at_120
  constructor
  · rintro ⟨hn,he,prior⟩
    rcases lt_trichotomy n 120 with h | h | h
    · have := before_quarter n hn (by omega)
      omega
    · exact h
    · have := prior 120 (by decide) h
      omega
  · rintro rfl
    exact ⟨by decide, by omega, fun j hj hlt => before_quarter j hj (by omega)⟩

end QuarterCrossing

namespace DyadicCross

open Erdos142 Finset GreedyProduct
open OMA.R_Erdos142_erdos_142_variants_lower_R2

/-- Reduction modulo the radix forces the three low digits to coincide. -/
theorem radix_product {q : ℕ} {D : Finset ℕ} (hq : 0 < q)
    (hd : D ⊆ range q) (hf : GreedyCyclic.ModThree q D) (u : ℕ) :
    r 3 u * D.card ≤ r 3 (q*u) := by
  simp only [r3_eq_roth]
  obtain ⟨U,hU,hcard,hfree⟩ := rothNumberNat_spec u
  have free : ThreeAPFree (pack q U D : Set ℕ) := by
    intro a ha b hb c hc he
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_pack.mp ha
    obtain ⟨j,hj,y,hy,rfl⟩ := mem_pack.mp hb
    obtain ⟨l,hl,z,hz,rfl⟩ := mem_pack.mp hc
    have hm : (q*i+x)+(q*l+z)=2*(q*j+y) := by omega
    obtain ⟨hxy,hyz⟩ := hf _ hx _ hy _ hz (GreedyCyclic.midpoint_mod hm)
    subst x
    subst z
    have high := GreedyCyclic.high_midpoint hq hm
    have hij : i=j := hfree hi hj hl (by omega)
    rw [hij]
  apply ThreeAPFree.le_rothNumberNat _ free
  · intro a ha
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_pack.mp ha
    calc
      q*i+x < q*i+q := Nat.add_lt_add_left (mem_range.mp (hd hx)) _
      _ = q*(i+1) := (Nat.mul_succ q i).symm
      _ ≤ q*u := Nat.mul_le_mul_left _ (mem_range.mp (hU hi))
  · rw [GreedyCyclic.card_pack (fun _ hx => mem_range.mp (hd hx)), hcard]

/-- A digit alphabet of density at least one in `2^s` multiplies the first
crossing scale by at least its radix once that radix fits. -/
theorem scale_radix {m s q : ℕ} {D : Finset ℕ} (hq : 0<q)
    (hd : D ⊆ range q) (hf : GreedyCyclic.ModThree q D)
    (hden : q ≤ 2^s * D.card) (hfit : q ≤ scale (m+s)) :
    q * scale m ≤ scale (m+s) := by
  let x := scale (m+s)
  let u := x/q
  have hx := scale_first (m+s)
  have hu : 0<u := (Nat.le_div_iff_mul_le hq).2 (by simpa [x] using hfit)
  have hqu : q*u ≤ x := by simpa [u,mul_comm] using Nat.div_mul_le_self x q
  by_contra! hsmall
  have hun : u<scale m := by
    by_contra! h
    exact hsmall.not_ge ((Nat.mul_le_mul_left q h).trans hqu)
  have hpre := (scale_first m).2.2 u hu hun
  have hprod := (radix_product hq hd hf u).trans (maxCard_monotone 3 hqu)
  have bound : q*(u+1) ≤ x := calc
    q*(u+1) ≤ q*(2^m*r 3 u) := Nat.mul_le_mul_left _ hpre
    _ ≤ (2^s * D.card)*(2^m*r 3 u) := Nat.mul_le_mul_right _ hden
    _ = 2^(m+s)*(r 3 u*D.card) := by rw [pow_add]; ring
    _ ≤ 2^(m+s)*r 3 x := Nat.mul_le_mul_left _ hprod
    _ = x := hx.2.1
  have hlt := Nat.lt_mul_of_div_lt (show x/q < u+1 by dsimp [u]; omega) hq
  rw [mul_comm q (u+1)] at bound
  omega

theorem pow_le_scale (m : ℕ) : 2^m ≤ scale m := by
  obtain ⟨hn, he, _⟩ := scale_first m
  have hr : 0 < r 3 (scale m) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at he
    omega
  exact (Nat.le_mul_of_pos_right _ hr).trans_eq he

theorem scale_radix_four {m : ℕ} (hm : 1≤ m) : 4*scale m ≤ scale (m+1) := by
  apply scale_radix (D := {0,1}) (by decide) (by decide)
    (by unfold GreedyCyclic.ModThree; decide) (by decide)
  exact (Nat.pow_le_pow_right (by decide : 0<2) (show 2≤ m+1 by omega)).trans (pow_le_scale _)

/-- Ten residues modulo 39 contain only constant modular midpoints. -/
def digits39 : Finset ℕ := {0,2,9,10,13,14,22,32,36,38}

theorem scale_radix_thirtynine {m : ℕ} (hm : 2≤ m) :
    39*scale m ≤ scale (m+2) := by
  apply scale_radix (D := digits39) (by decide) (by decide)
    (by unfold GreedyCyclic.ModThree digits39; decide) (by decide)
  have hpow := (Nat.pow_le_pow_right (by decide : 0<2) hm).trans (pow_le_scale m)
  have hfirst := scale_radix_four (m := m) (by omega)
  have hnext := scale_radix_four (m := m+1) (by omega)
  rw [show m+1+1=m+2 by omega] at hnext
  omega

end DyadicCross

namespace DyadicCross

open Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2

private theorem r3_le_r4 (n : ℕ) : r 3 n ≤ r 4 n := by
  obtain ⟨A,hA,hf,hc⟩ := extremizer (by decide : 1<3) n
  rw [← hc]
  apply card_le_maxCard hA
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
  rintro ⟨a,d,hd,h⟩
  exact no_positive_step (by decide : 1<3) hf ⟨a,d,hd,fun i hi => h i (by omega)⟩

/-- Uniform comparison at every crossing precludes exponents above one. -/
theorem exponent_le_one {θ C : ℝ}
    (h : ∀ m n : ℕ, First m n → (r 4 n : ℝ) ≤ C*n*((1 : ℝ)/2^m)^θ) : θ ≤ 1 := by
  by_contra! ht
  have hbase : (2:ℝ) < (2:ℝ)^θ := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1 < (2:ℝ)) ht
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt C ((one_lt_div (by norm_num : 0 < (2:ℝ))).mpr hbase)
  let n := scale m
  have hn : First m n := scale_first m
  have he : (2:ℝ)^m * (r 3 n : ℝ) = n := by exact_mod_cast hn.2.1
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast hn.1
  have hpos : 0 < (r 3 n : ℝ) := by
    apply pos_of_mul_pos_right (a := (2:ℝ)^m) _ (by positivity)
    simpa only [he] using hnpos
  have hden : ((1:ℝ) / 2^m)^θ = ((2^θ)^m)⁻¹ := by
    rw [one_div, Real.inv_rpow (by positivity : 0 ≤ (2:ℝ)^m), Real.rpow_pow_comm (by norm_num : 0 ≤ (2:ℝ))]
  have hlo : (r 3 n:ℝ) ≤ C*n/((2:ℝ)^θ)^m := by
    have h34 : (r 3 n:ℝ) ≤ r 4 n := by exact_mod_cast r3_le_r4 n
    have hh := h34.trans (h m n hn)
    rw [hden] at hh
    simpa only [div_eq_mul_inv] using hh
  have hu := (le_div_iff₀ (by positivity : 0 < ((2:ℝ)^θ)^m)).mp hlo
  rw [← he, ← mul_assoc] at hu
  have hb : ((2:ℝ)^θ)^m ≤ C*2^m := by
    rw [mul_comm (r 3 n : ℝ)] at hu
    exact le_of_mul_le_mul_right hu hpos
  rw [div_pow] at hm
  exact (not_lt_of_ge ((div_le_iff₀ (by positivity)).mpr hb)) hm

end DyadicCross

namespace DyadicCross

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R2

/-- Mathlib's finite Behrend sphere estimate at an enlarged radix. -/
theorem finite_sphere_card {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    d^(k-2) ≤ k * r 3 ((2*d)^k) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hR := (div_le_iff₀ hkR).mp (Behrend.bound_aux hd.ne' hk)
  have h : d^(k-2) ≤ rothNumberNat ((2*d-1)^k) * k := by exact_mod_cast hR
  rw [r3_eq_roth]
  calc
    d^(k-2) ≤ rothNumberNat ((2*d-1)^k) * k := h
    _ ≤ rothNumberNat ((2*d)^k) * k := Nat.mul_le_mul_right k
      (rothNumberNat.mono (Nat.pow_le_pow_left (Nat.sub_le (2*d) 1) k))
    _ = k * rothNumberNat ((2*d)^k) := Nat.mul_comm _ _

/-- For dimension 2t and digit radius 2^t, the finite sphere estimate has the
    following exact integer density loss. -/
theorem quadratic_sphere_density (t : ℕ) (ht : 1 ≤ t) :
    2^(2*t*(t+1)) ≤ (2*t*2^(4*t)) * r 3 (2^(2*t*(t+1))) := by
  have hend : (2*(2:ℕ)^t)^(2*t) = 2^(2*t*(t+1)) := by
    rw [← pow_succ' (2:ℕ) t, ← pow_mul, Nat.mul_comm (t+1) (2*t)]
  have hcard := finite_sphere_card (k := 2*t) (d := 2^t) (by omega) (by positivity)
  rw [hend] at hcard
  have hs : 2*t-2+2 = 2*t := by omega
  have hpower : 4*t + t*(2*t-2) = 2*t*(t+1) := calc
    4*t + t*(2*t-2) = t*((2*t-2)+2)+2*t := by ring
    _ = 2*t*(t+1) := by rw [hs]; ring
  calc
    2^(2*t*(t+1)) = 2^(4*t) * ((2:ℕ)^t)^(2*t-2) := by rw [← pow_mul, ← pow_add, hpower]
    _ ≤ 2^(4*t) * ((2*t) * r 3 (2^(2*t*(t+1)))) := Nat.mul_le_mul_left _ hcard
    _ = (2*t*2^(4*t)) * r 3 (2^(2*t*(t+1))) := by ring

private theorem sphere_blocks (n q : ℕ) : r 3 (q*n) ≤ q * r 3 n := by
  induction q with
  | zero =>
    simp only [Nat.zero_mul]
    apply csSup_le'
    rintro _ ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS
  | succ q ih =>
    simpa only [Nat.succ_mul] using (maxCard_add_le 3 (q*n) n).trans (Nat.add_le_add_right ih _)

private theorem sphere_subdivision {x N : ℕ} (hx : 0 < x) (hle : x ≤ N) :
    x * r 3 N ≤ 2*N * r 3 x := by
  let q := N/x + 1
  have hquot : r 3 N ≤ q*r 3 x := (maxCard_monotone 3
    (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (N/x)) hx).le).trans (sphere_blocks x q)
  have hmul : x*q ≤ 2*N := by
    dsimp [q]
    rw [Nat.mul_succ]
    have := Nat.mul_div_le N x
    omega
  calc
    x * r 3 N ≤ x*(q*r 3 x) := Nat.mul_le_mul_left x hquot
    _ = (x*q)*r 3 x := (Nat.mul_assoc _ _ _).symm
    _ ≤ 2*N*r 3 x := Nat.mul_le_mul_right _ hmul

/-- A crossing anywhere inside an interval can lose at most twice the inverse
    three-free density on the whole interval. -/
theorem crossing_cost {m x N B : ℕ} (hx : 0 < x) (hle : x ≤ N)
    (he : 2^m * r 3 x = x) (hden : N ≤ B * r 3 N) : 2^m ≤ 2*B := by
  have hsub := sphere_subdivision hx hle
  have hRx : 0 < r 3 x := by
    by_contra! hz
    rw [show r 3 x = 0 by omega, Nat.mul_zero] at he
    omega
  have hRN : 0 < r 3 N := by
    by_contra! hz
    rw [show r 3 N = 0 by omega, Nat.mul_zero] at hden
    omega
  have hcancel : 2^m * r 3 N ≤ 2*N := by
    apply Nat.le_of_mul_le_mul_right _ hRx
    calc
      (2^m * r 3 N) * r 3 x = (2^m * r 3 x) * r 3 N := by ring
      _ = x * r 3 N := by rw [he]
      _ ≤ (2*N) * r 3 x := hsub
  apply Nat.le_of_mul_le_mul_right _ hRN
  calc
    2^m * r 3 N ≤ 2*N := hcancel
    _ ≤ 2*(B * r 3 N) := Nat.mul_le_mul_left 2 hden
    _ = (2*B) * r 3 N := (Nat.mul_assoc _ _ _).symm

/-- At these explicit parameters the quadratic interval lies strictly before
    the first crossing at level m. -/
theorem scale_beyond_sphere (m t : ℕ) (ht : 1 ≤ t)
    (hm : 2*(2*t)*2^(4*t) < 2^m) : 2^(2*t*(t+1)) < scale m := by
  by_contra! hle
  have hx := scale_first m
  have hfinal := crossing_cost hx.1 hle hx.2.1 (quadratic_sphere_density t ht)
  rw [← Nat.mul_assoc] at hfinal
  omega

/-- Setting m directly from the digit parameter discharges the density loss. -/
theorem scale_sphere_log (t : ℕ) (ht : 1 ≤ t) :
    2^(2*t*(t+1)) < scale (4*t + Nat.log 2 t + 3) := by
  apply scale_beyond_sphere _ _ ht
  have hlog : t < 2^(Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self (by decide) t
  have hpow : (0 : ℕ) < 2^(4*t) := by positivity
  calc
    2*(2*t)*2^(4*t) = (4*t)*2^(4*t) := by ring
    _ < (4 * 2^(Nat.log 2 t+1))*2^(4*t) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hlog (by decide)) hpow
    _ = 2^(4*t + Nat.log 2 t + 3) := by
      rw [show 4*t + Nat.log 2 t + 3 = (2 + (Nat.log 2 t + 1)) + 4*t by omega]
      rw [pow_add (2:ℕ) (2+(Nat.log 2 t+1)) (4*t), pow_add (2:ℕ) 2 (Nat.log 2 t+1)] <;> norm_num

end DyadicCross

namespace DyadicCross

private theorem linear_lt_two_pow {t : ℕ} (ht : 5 ≤ t) : 4*t < 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- A uniform lower bound on the location of every dyadic crossing from level 25. -/
theorem scale_quadratic_floor {m : ℕ} (hm : 25 ≤ m) :
    2^(2*(m/5)*(m/5+1)) < scale m := by
  let t := m/5
  have ht : 5 ≤ t := by dsimp [t]; omega
  apply scale_beyond_sphere m t (by omega)
  calc
    2*(2*t)*2^(4*t) < 2^t * 2^(4*t) :=
      Nat.mul_lt_mul_of_pos_right (by simpa only [← Nat.mul_assoc] using linear_lt_two_pow ht)
        (by positivity)
    _ = 2^(5*t) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2^m := Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [t]; omega)

end DyadicCross


namespace DyadicCross
open Erdos142

theorem scale_supermul (m s : ℕ) : 2 * scale s * scale m ≤ scale (m+s+1) :=
  crossing_product (scale_first m) (scale_first s) (scale_first (m+s+1))

theorem scale_two_lower : 120 ≤ scale 2 := by
  by_contra! h
  have hx := scale_first 2
  have hp := QuarterCrossing.before_quarter (scale 2) hx.1 (by omega)
  have he : 4*r 3 (scale 2) = scale 2 := hx.2.1
  omega

theorem scale_step_three (m : ℕ) : 240 * scale m ≤ scale (m+3) :=
  (Nat.mul_le_mul_right (scale m) (Nat.mul_le_mul_left 2 scale_two_lower)).trans (scale_supermul m 2)

theorem scale_five_lower : 28800 ≤ scale 5 :=
  (Nat.mul_le_mul_left 240 scale_two_lower).trans (scale_step_three 2)

end DyadicCross

#print axioms DyadicCross.r3_eq_roth
#print axioms DyadicCross.product_bound
#print axioms DyadicCross.first_exists_unique
#print axioms DyadicCross.scale_one
#print axioms DyadicCross.constant_at_one
#print axioms QuarterCrossing.before_quarter
#print axioms QuarterCrossing.lower_at_120
#print axioms DyadicCross.scale_supermul
#print axioms DyadicCross.scale_five_lower
#print axioms DyadicCross.scale_radix
#print axioms DyadicCross.scale_radix_thirtynine
#print axioms DyadicCross.exponent_le_one
#print axioms DyadicCross.crossing_cost
#print axioms DyadicCross.scale_sphere_log
#print axioms DyadicCross.scale_quadratic_floor
#print axioms QuarterCrossing.first_quarter_iff_of_upper
