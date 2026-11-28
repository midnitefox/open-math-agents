import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1
import Mathlib

/-!
# Counting maximum progression-free sets between 2k and 3k−3

On this interval the largest k-progression-free subsets omit exactly two points.
`CountExtremizers.number_of_maximum_sets` counts all distinct choices. Their
ordered missing positions determine two coordinates in a triangle, with parity
dictating which rows contribute. The count is the integer part of
(3k−N+(k mod 2))²/4. A set and its reflection are counted separately when distinct.

Developed by midnitefox for the Left to Solve Erdős 142 event.
-/

namespace PairTriangle

open Finset

/-- The two specified integers hit every positive-step progression of length k in [1,N]. -/
def Hits (k N x y : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → (∀ i < k, a + i * d ∈ Icc 1 N) →
    ∃ i < k, a + i * d = x ∨ a + i * d = y

theorem geometry {k N x y : ℕ} (hk : 4 ≤ k) (hlo : 2 * k ≤ N)
    (hhi : N ≤ 3 * k - 3) (hxy : x < y) :
    Hits k N x y ↔ N - 2 * k + 1 ≤ x ∧ x ≤ k ∧ N - k + 1 ≤ y ∧ y ≤ 2 * k ∧
      y ≤ x + k ∧ x % 2 ≠ y % 2 := by
  constructor
  · intro hit
    obtain ⟨i, hi, hfirst⟩ := hit 1 1 (by omega)
      (fun i hi ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
    obtain ⟨j, hj, hlast⟩ := hit (N - k + 1) 1 (by omega)
      (fun j hj ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
    have hx : x ≤ k := by omega
    have hy : N - k + 1 ≤ y := by omega
    obtain ⟨t, ht, hmid⟩ := hit (x + 1) 1 (by omega)
      (fun t ht ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
    have hgap : y ≤ x + k := by omega
    have chains (u : ℕ) (hu : 1 ≤ u) (hend : u + 2 * k - 1 ≤ N) :
        u ≤ x ∧ y ≤ u + 2 * k - 1 ∧ x % 2 ≠ y % 2 := by
      obtain ⟨v, hv, h₀⟩ := hit u 2 (by omega)
        (fun v hv ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
      obtain ⟨w, hw, h₁⟩ := hit (u + 1) 2 (by omega)
        (fun w hw ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
      rcases h₀ with he | he <;> rcases h₁ with hf | hf <;> omega
    have front := chains 1 (by omega) (by omega)
    have back := chains (N - 2 * k + 1) (by omega) (by omega)
    exact ⟨back.1, hx, hy, by omega, hgap, front.2.2⟩
  · rintro ⟨xl, xu, yl, yu, gap, parity⟩ a d hd hmem
    have ha := (mem_Icc.mp (hmem 0 (by omega))).1
    have hb := (mem_Icc.mp (hmem (k - 1) (by omega))).2
    have hstep : d ≤ 2 := by
      by_contra! hbig
      have := Nat.mul_le_mul_left (k - 1) (show 3 ≤ d by omega)
      omega
    rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
    · by_cases hax : a ≤ x
      · exact ⟨x - a, by omega, Or.inl (by omega)⟩
      · exact ⟨y - a, by omega, Or.inr (by omega)⟩
    · have inside (z : ℕ) (zl : N - 2 * k + 1 ≤ z) (zu : z ≤ 2 * k)
          (hp : z % 2 = a % 2) : ∃ i < k, a + i * 2 = z := by
        refine ⟨(z - a) / 2, ?_, ?_⟩ <;> omega
      by_cases hx : x % 2 = a % 2
      · obtain ⟨i, hi, he⟩ := inside x xl (by omega) hx
        exact ⟨i, hi, Or.inl he⟩
      · obtain ⟨i, hi, he⟩ := inside y (by omega) yu (by omega)
        exact ⟨i, hi, Or.inr he⟩

/-- Translation into one-based triangle coordinates retains exactly one parity of diagonals. -/
theorem ordered_iff {k N x y : ℕ} (hk : 4 ≤ k) (hlo : 2 * k ≤ N)
    (hhi : N ≤ 3 * k - 3) (hxy : x < y) :
    Hits k N x y ↔ ∃ i j : ℕ, 1 ≤ j ∧ j ≤ i ∧ i ≤ 3 * k - N ∧
      (i - j) % 2 = (k - 1) % 2 ∧ x = N - 2 * k + i ∧ y = N - k + j := by
  rw [geometry hk hlo hhi hxy]
  constructor
  · rintro ⟨xl, xu, yl, yu, hgap, hp⟩
    refine ⟨x - (N - 2 * k), y - (N - k), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨i, j, hj, hji, hi, hp, rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end PairTriangle

namespace ParityTriangleCount

open Finset
open scoped BigOperators

lemma row_card {k s i : ℕ} (hk : 0 < k) (hi : i ≤ s) :
    ((Icc 1 s).filter (fun j => j ≤ i ∧ (i - j) % 2 = (k - 1) % 2)).card =
      (i + k % 2) / 2 := by
  have hp : (k - 1) % 2 + k % 2 = 1 := by omega
  rw [← card_range ((i + k % 2) / 2)]
  apply card_bij (fun j _ => (i - j) / 2)
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    apply mem_range.mpr
    omega
  · intro x hx y hy he
    simp only [mem_filter, mem_Icc] at hx hy
    omega
  · intro b hb
    have hbound := mem_range.mp hb
    refine ⟨i - (2 * b + (k - 1) % 2), mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> omega

lemma square_succ (n : ℕ) :
    (n + 1) / 2 + n ^ 2 / 4 = (n + 1) ^ 2 / 4 := by
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show (2 * t) ^ 2 = 4 * t ^ 2 by ring,
      show (2 * t + 1) ^ 2 = 4 * t ^ 2 + 4 * t + 1 by ring]
    omega
  · rw [show (2 * t + 1) ^ 2 = 4 * t ^ 2 + 4 * t + 1 by ring,
      show (2 * t + 1 + 1) ^ 2 = 4 * t ^ 2 + 8 * t + 4 by ring]
    omega

lemma sum_rows (k s : ℕ) :
    (∑ i ∈ Icc 1 s, (i + k % 2) / 2) = (s + k % 2) ^ 2 / 4 := by
  induction s with
  | zero =>
    have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases h with h | h <;> simp [h]
  | succ s ih =>
    have hs : Icc 1 (s + 1) = insert (s + 1) (Icc 1 s) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hs, sum_insert (by simp), ih, show s + 1 + k % 2 = s + k % 2 + 1 by omega]
    exact square_succ _

theorem card {s k : ℕ} (hk : 0 < k) :
    (((Icc 1 s) ×ˢ (Icc 1 s)).filter (fun v : ℕ × ℕ =>
      v.2 ≤ v.1 ∧ (v.1 - v.2) % 2 = (k - 1) % 2)).card = (s + k % 2) ^ 2 / 4 := by
  calc
    _ = ∑ i ∈ Icc 1 s, ((Icc 1 s).filter
        (fun j => j ≤ i ∧ (i - j) % 2 = (k - 1) % 2)).card := by
      simp only [Finset.card_filter, sum_product]
    _ = ∑ i ∈ Icc 1 s, (i + k % 2) / 2 :=
      sum_congr rfl (fun i hi => row_card hk (mem_Icc.mp hi).2)
    _ = _ := sum_rows k s

end ParityTriangleCount

namespace TwoHoleComplements

open Finset OMA.R_Erdos142_erdos_142_variants_lower_R2
  OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

noncomputable def winningPairs (k N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Icc 1 N) ×ˢ (Icc 1 N)).filter
    (fun p ↦ p.1 < p.2 ∧ PairTriangle.Hits k N p.1 p.2)

noncomputable def optimalSets (k N : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((Icc 1 N).powersetCard (N - 2)).filter (fun S ↦ (S : Set ℕ).IsAPOfLengthFree k)

theorem mem_winningPairs {k N : ℕ} {p : ℕ × ℕ} :
    p ∈ winningPairs k N ↔ p.1 ∈ Icc 1 N ∧ p.2 ∈ Icc 1 N ∧
      p.1 < p.2 ∧ PairTriangle.Hits k N p.1 p.2 := by
  classical
  simp [winningPairs, and_assoc]

theorem complement_free_iff {k N x y : ℕ} (hk : 1 < k) :
    ((Icc 1 N \ {x, y} : Finset ℕ) : Set ℕ).IsAPOfLengthFree k ↔
      PairTriangle.Hits k N x y := by
  classical
  constructor
  · intro hf a d hd hfit
    by_contra hn
    apply no_positive_step hk hf
    refine ⟨a, d, hd, fun i hi ↦ ?_⟩
    exact mem_sdiff.mpr ⟨hfit i hi, fun he ↦ hn ⟨i, hi, by simpa using he⟩⟩
  · intro hit
    apply free_of_noAP hk
    rintro ⟨a, d, hd, hmem⟩
    obtain ⟨i, hi, he⟩ := hit a d hd (fun i hi ↦ (mem_sdiff.mp (hmem i hi)).1)
    exact (mem_sdiff.mp (hmem i hi)).2 (by simpa using he)

theorem card_optimalSets {k N : ℕ} (hk : 1 < k) (hN : 2 ≤ N) :
    (optimalSets k N).card = (winningPairs k N).card := by
  classical
  let I := Icc 1 N
  have hsize : I.card = N := by simp [I]
  let rest (p : ℕ × ℕ) : Finset ℕ := I \ {p.1, p.2}
  have fits {p : ℕ × ℕ} (hp : p ∈ winningPairs k N) : ({p.1, p.2} : Finset ℕ) ⊆ I := by
    obtain ⟨hx, hy, _, _⟩ := mem_winningPairs.mp hp
    intro z hz
    rcases Finset.mem_insert.mp hz with e | e
    · exact e.symm ▸ hx
    · exact (Finset.mem_singleton.mp e).symm ▸ hy
  symm
  apply Finset.card_nbij rest
  · intro p hp
    obtain ⟨_, _, hxy, hhit⟩ := mem_winningPairs.mp hp
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, (complement_free_iff hk).mpr hhit⟩
    change (I \ {p.1, p.2}).card = N - 2
    rw [card_sdiff_of_subset (fits hp), hsize, card_pair hxy.ne]
  · intro p hp q hq he
    have hs := congrArg (fun T : Finset ℕ ↦ I \ T) he
    change I \ (I \ {p.1, p.2}) = I \ (I \ {q.1, q.2}) at hs
    rw [Finset.sdiff_sdiff_eq_self (fits hp), Finset.sdiff_sdiff_eq_self (fits hq)] at hs
    have memq (v : ℕ) (hv : v ∈ ({p.1, p.2} : Finset ℕ)) : v = q.1 ∨ v = q.2 := by
      rw [hs] at hv
      simpa using hv
    have h₁ := memq p.1 (by simp)
    have h₂ := memq p.2 (by simp)
    have hlt := (mem_winningPairs.mp hp).2.2.1
    have hlt' := (mem_winningPairs.mp hq).2.2.1
    exact Prod.ext (by omega) (by omega)
  · intro S hS
    obtain ⟨ht, hf⟩ := mem_filter.mp hS
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
    have htwo : (I \ S).card = 2 := by
      rw [card_sdiff_of_subset hsub, hsize, hcard]
      omega
    obtain ⟨u, v, hne, he⟩ := Finset.card_eq_two.mp htwo
    have ordered : ∃ x y : ℕ, x < y ∧ I \ S = {x, y} := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨u, v, h, he⟩
      · refine ⟨v, u, h, he.trans ?_⟩
        ext z
        simp [or_comm]
    obtain ⟨x, y, hxy, hdel⟩ := ordered
    have hcomp : I \ {x, y} = S := by rw [← hdel, Finset.sdiff_sdiff_eq_self hsub]
    have hpair : ({x, y} : Finset ℕ) ⊆ I := by rw [← hdel]; exact sdiff_subset
    refine ⟨(x, y), mem_winningPairs.mpr ⟨hpair (by simp), hpair (by simp), hxy, ?_⟩, hcomp⟩
    apply (complement_free_iff hk).mp
    change ((I \ {x, y} : Finset ℕ) : Set ℕ).IsAPOfLengthFree k
    rwa [hcomp]

end TwoHoleComplements

open Finset

namespace CountExtremizers

/-- Exact number of distinct two-hole covers, counting increasing pairs once. -/
theorem pair_count {k N : ℕ} (hk : 4 ≤ k) (hlo : 2*k ≤ N) (hhi : N ≤ 3*k-3) :
    (TwoHoleComplements.winningPairs k N).card = (3*k-N + k%2)^2 / 4 := by
  classical
  let s := 3*k-N
  let Δ := ((Icc 1 s) ×ˢ (Icc 1 s)).filter
    (fun v : ℕ × ℕ => v.2 ≤ v.1 ∧ (v.1-v.2)%2 = (k-1)%2)
  suffices H : Δ.card = (TwoHoleComplements.winningPairs k N).card by
    rw [← H]
    exact ParityTriangleCount.card (by omega : 0 < k)
  let f (v : ℕ × ℕ) : ℕ × ℕ := (N-2*k+v.1, N-k+v.2)
  apply card_bij (fun v _ ↦ f v)
  · rintro ⟨i,j⟩ hv
    obtain ⟨hp,hij,hpar⟩ := mem_filter.mp hv
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    change i ≤ 3*k-N at hi2
    change j ≤ 3*k-N at hj2
    change j ≤ i at hij
    have hxy : N-2*k+i < N-k+j := by omega
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩, mem_Icc.mpr ⟨?_,?_⟩⟩, hxy, ?_⟩
    · change 1 ≤ N-2*k+i; omega
    · change N-2*k+i ≤ N; omega
    · change 1 ≤ N-k+j; omega
    · change N-k+j ≤ N; omega
    · exact (PairTriangle.ordered_iff hk hlo hhi hxy).2 ⟨i,j,hj1,hij,hi2,hpar,rfl,rfl⟩
  · rintro ⟨i,j⟩ _ ⟨v,w⟩ _ h
    apply Prod.ext
    · exact Nat.add_left_cancel (congrArg Prod.fst h)
    · exact Nat.add_left_cancel (congrArg Prod.snd h)
  · rintro ⟨x,y⟩ hp
    obtain ⟨_, hxy, hit⟩ := mem_filter.mp hp
    obtain ⟨i,j,hj,hji,his,hpar,hx,hy⟩ := (PairTriangle.ordered_iff hk hlo hhi hxy).1 hit
    refine ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,his⟩,
      mem_Icc.mpr ⟨hj,by change j ≤ 3*k-N; omega⟩⟩,hji,hpar⟩,?_⟩
    exact Prod.ext hx.symm hy.symm

end CountExtremizers

namespace CountExtremizers

/-- Number of k-AP-free complements with exactly two holes.
These are the maximum sets on the indicated range, as proved by
`DiagonalTheorems.middle` in ExactFiniteWindows. -/
theorem number_of_maximum_sets {k N : ℕ} (hk : 4 ≤ k) (hlo : 2*k ≤ N) (hhi : N ≤ 3*k-3) :
    (TwoHoleComplements.optimalSets k N).card = (3*k-N+k%2)^2/4 :=
  (TwoHoleComplements.card_optimalSets (by omega : 1 < k) (by omega : 2 ≤ N)).trans
    (pair_count hk hlo hhi)

end CountExtremizers
