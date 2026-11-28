import PRNExtraction
import Mathlib.Data.Nat.MaxPowDiv

/-! Finite palette criteria for covering sets of integers by three-term-progression-free classes. -/

/- Coloring by earlier witnesses to nonconstant progressions. -/

namespace PRNLocalPalette
open Finset

/-- A bounded list of earlier neighbors permits greedy coloring with a fixed palette. -/
theorem color_prefix (D : ℕ → Finset ℕ) (q : ℕ) (hq : 0 < q)
    (hlt : ∀ n a, a ∈ D n → a < n) (hsize : ∀ n, (D n).card < q) (N : ℕ) :
    ∃ col : ℕ → Fin q, ∀ x < N, ∀ a ∈ D x, col a ≠ col x := by
  classical
  induction N with
  | zero => exact ⟨fun _ => ⟨0,hq⟩,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨col,hcol⟩ := ih
    have hcount : ((D n).image col).card < (univ : Finset (Fin q)).card := by
      simpa using card_image_le.trans_lt (hsize n)
    obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hcount
    let col' : ℕ → Fin q := fun t => if t = n then i else col t
    refine ⟨col',?_⟩
    intro x hx a ha
    have hax := hlt x a ha
    by_cases he : x = n
    · subst x
      have hh : col a ≠ i := fun h => hi (mem_image.mpr ⟨a,ha,h⟩)
      simpa [col',Nat.ne_of_lt hax] using hh
    · have han : a ≠ n := by omega
      simpa [col',he,han] using hcol x (by omega) a ha

/-- For each three-term progression it suffices to link any two of its terms. Only the
number of earlier neighbors per point counts toward the palette size. -/
theorem witness_cover (S : Finset ℕ) {N q : ℕ} (hSN : S ⊆ Icc 1 N) (hq : 0 < q)
    (D : ℕ → Finset ℕ) (hlt : ∀ n a, a ∈ D n → a < n) (hsize : ∀ n, (D n).card < q)
    (hhit : ∀ a d : ℕ, 0 < d → a ∈ S → a+d ∈ S → a+2*d ∈ S →
      a ∈ D (a+d) ∨ a+d ∈ D (a+2*d) ∨ a ∈ D (a+2*d)) :
    ∃ B : Fin q → Finset ℕ, S ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  obtain ⟨col,hcol⟩ := color_prefix D q hq hlt hsize (N+1)
  let B := fun i : Fin q => S.filter fun x => col x = i
  refine ⟨B,?_,fun i => ⟨filter_subset _ _,?_⟩⟩
  · intro x hx
    exact mem_biUnion.mpr ⟨col x,mem_univ _,mem_filter.mpr ⟨hx,rfl⟩⟩
  · apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
    rintro ⟨a,d,hd,h⟩
    have h₀ : a ∈ B i := by simpa using h 0 (by decide)
    have h₁ : a+d ∈ B i := by simpa using h 1 (by decide)
    have h₂ : a+2*d ∈ B i := by simpa using h 2 (by decide)
    obtain ⟨h₀S,h₀c⟩ := mem_filter.mp h₀
    obtain ⟨h₁S,h₁c⟩ := mem_filter.mp h₁
    obtain ⟨h₂S,h₂c⟩ := mem_filter.mp h₂
    have hx₁ := (mem_Icc.mp (hSN h₁S)).2
    have hx₂ := (mem_Icc.mp (hSN h₂S)).2
    rcases hhit a d hd h₀S h₁S h₂S with hlink | hlink | hlink
    · exact hcol _ (by omega) _ hlink (h₀c.trans h₁c.symm)
    · exact hcol _ (by omega) _ hlink (h₁c.trans h₂c.symm)
    · exact hcol _ (by omega) _ hlink (h₀c.trans h₂c.symm)

/-- A point needs to avoid only the colors on the lower halves of progressions it centers. -/
def earlierCenters (S : Finset ℕ) (x : ℕ) : Finset ℕ :=
  S.filter fun a => a < x ∧ 2*x-a ∈ S ∧ x ∈ S

theorem center_cover (S : Finset ℕ) {N q : ℕ} (hSN : S ⊆ Icc 1 N) (hq : 0 < q)
    (hsize : ∀ x ∈ S, (earlierCenters S x).card < q) :
    ∃ B : Fin q → Finset ℕ, S ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  apply witness_cover S hSN hq (earlierCenters S) (fun _ _ ha => (mem_filter.mp ha).2.1)
  · intro x
    by_cases hx : x ∈ S
    · exact hsize x hx
    · simpa [earlierCenters,hx] using hq
  · intro a d hd ha hb hc
    exact Or.inl (mem_filter.mpr ⟨ha,by omega,by simpa only [show 2*(a+d)-a=a+2*d by omega] using hc,hb⟩)

end PRNLocalPalette


namespace PRNValuationCover

open Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

/-- The binary digit at position j changes after an odd multiple of 2^j. -/
private lemma odd_shift (n j u : ℕ) (hu : ¬ 2 ∣ u) :
    n / 2^j % 2 ≠ (n + 2^j*u) / 2^j % 2 := by
  rw [Nat.add_mul_div_left _ _ (by positivity)]
  omega

/-- A three-term progression is split by either of two adjacent digit positions. -/
theorem gap_digits (n d : ℕ) (hd : 0 < d) :
    let j := padicValNat 2 d
    (n / 2^j % 2 ≠ (n+d) / 2^j % 2) ∧
    (n / 2^(j+1) % 2 ≠ (n+2*d) / 2^(j+1) % 2) := by
  let j := padicValNat 2 d
  let u := Nat.divMaxPow d 2
  have hu : ¬ 2 ∣ u := Nat.not_dvd_divMaxPow (by decide) hd.ne'
  have e : 2^j*u = d := Nat.pow_padicValNat_mul_divMaxPow 2 d
  have e' : 2^(j+1)*u = 2*d := by rw [pow_succ, ← e]; ring
  exact ⟨by simpa only [e] using odd_shift n j u hu,
    by simpa only [e'] using odd_shift n (j+1) u hu⟩

/-- For each realized nonzero gap, J meets the pair consisting of its valuation and
the next position. Consecutive gap valuations can share a recorded digit. -/
def HitsGaps (S J : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → a ∈ S → a+d ∈ S → a+2*d ∈ S →
    padicValNat 2 d ∈ J ∨ padicValNat 2 d + 1 ∈ J

/-- The recorded binary digits, in increasing order of position when enumerated. -/
def digits (J : Finset ℕ) (x : ℕ) (j : ↥J) : Fin 2 :=
  ⟨x / 2^j.val % 2, Nat.mod_lt _ (by decide)⟩

private lemma fiber_free (S J : Finset ℕ) (hJ : HitsGaps S J) (c : ↥J → Fin 2) :
    ((S.filter (fun x => digits J x = c) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  apply free_of_noAP (by decide : 1 < 3)
  rintro ⟨a,d,hd,hmem⟩
  have h₀ := Finset.mem_filter.mp (show a ∈ S.filter (fun x => digits J x = c) by
    simpa only [Nat.zero_mul, Nat.add_zero] using hmem 0 (by decide))
  have h₁ := Finset.mem_filter.mp (show a+d ∈ S.filter (fun x => digits J x = c) by
    simpa only [Nat.one_mul] using hmem 1 (by decide))
  have h₂ := Finset.mem_filter.mp (hmem 2 (by decide))
  obtain ⟨hlo,hhi⟩ := gap_digits a d hd
  rcases hJ a d hd h₀.1 h₁.1 h₂.1 with hj | hj
  · exact hlo (congrArg Fin.val (congrFun (h₀.2.trans h₁.2.symm) ⟨_,hj⟩))
  · exact hhi (congrArg Fin.val (congrFun (h₀.2.trans h₂.2.symm) ⟨_,hj⟩))

/-- Partition the support by its binary digits in J, using one label per digit vector. -/
theorem valuation_cover (S J : Finset ℕ) (hJ : HitsGaps S J) :
    ∃ B : Fin (2^J.card) → Finset ℕ, S ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let e : (↥J → Fin 2) ≃ Fin (2^J.card) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun i => S.filter (fun x => digits J x = e.symm i), ?_,
    fun i => ⟨Finset.filter_subset _ _, fiber_free S J hJ (e.symm i)⟩⟩
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨e (digits J x), mem_univ _, Finset.mem_filter.mpr ⟨hx, by simp⟩⟩

/-- The dyadic criterion in the palette budget of the dense covering problem. -/
theorem valuation_budget {N : ℕ} {S J : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hJ : HitsGaps S J) (hbudget : 4^J.card * S.card ≤ N) :
    ∃ (q : ℕ) (B : Fin q → Finset ℕ), S ⊆ univ.biUnion B ∧
      (∀ i, B i ⊆ Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      q^2*S.card ≤ N := by
  obtain ⟨B,hcover,hB⟩ := valuation_cover S J hJ
  have he : ((2:ℕ)^J.card)^2 = (4:ℕ)^J.card := calc
    _ = ((2:ℕ)^2)^J.card := by rw [← pow_mul, ← pow_mul, Nat.mul_comm J.card 2]
    _ = _ := rfl
  exact ⟨_,B,hcover,fun i => ⟨(hB i).1.trans hS,(hB i).2⟩,by simpa only [he] using hbudget⟩

end PRNValuationCover

#print axioms PRNLocalPalette.color_prefix
#print axioms PRNLocalPalette.witness_cover
#print axioms PRNLocalPalette.center_cover
#print axioms PRNValuationCover.gap_digits
#print axioms PRNValuationCover.valuation_cover
#print axioms PRNValuationCover.valuation_budget
