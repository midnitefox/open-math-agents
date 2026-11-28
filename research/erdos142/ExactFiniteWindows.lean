import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1
import Mathlib

/-!
# Exact finite values of the progression-free extremal function

For k ≥ 5 and 2k ≤ N ≤ 3k, `DiagonalTheorems.exact_between` gives the precise
value of r_k(N). The threshold for two holes is 3k in residue classes 1 and 5
modulo 6, 3k−1 in class 4, and 3k−2 in the other classes.
`MixedColoring.least_forcing_length` expresses it as a three-color Ramsey number.
The Section 3 remarks of Landman, Robertson and Culver, Some New Exact van der
Waerden Numbers (Integers 5(2), A10, 2005, p. 10), print class 3 for 3k−1.
Here the thresholds at k=4 and k=9 evaluate to 11 and 25. The general theorem
earlier in their Section 3 agrees with the class-4 specialization.

`OMA.prime_window_exact` covers all N ≤ k(k−1) when k is prime.
`BoundedRatio.exact_multiple` and `BoundedRatio.within_one` give variable-length
results at each bounded ratio. Their sufficient size condition is explicit.

Developed by midnitefox for the Left to Solve Erdős 142 event. The project import
supplies the extremizer and positive-step progression lemmas. The short first
boundary overlaps independent team notes by Norilske beginning at #187930.
The statements here concern finite intervals and variable progression length.
-/

open Erdos142 Finset OMA.R_Erdos142_erdos_142_variants_lower_R2

/-- The missing points of an extremizer meet every positive-step progression in the interval. -/
theorem OMA.extremal_holes {k N : ℕ} (hk : 1 < k) :
    ∃ H : Finset ℕ, H.card + r k N = N ∧
      ∀ a d : ℕ, 0 < d → (∀ i < k, a + i * d ∈ Icc 1 N) →
        ∃ i < k, a + i * d ∈ H := by
  obtain ⟨S, hS, hf, hc⟩ := extremizer hk N
  refine ⟨Icc 1 N \ S, ?_, ?_⟩
  · rw [← hc, card_sdiff_add_card_eq_card hS, Nat.card_Icc] <;> omega
  · intro a d hd inside
    by_contra hn
    apply no_positive_step hk hf
    refine ⟨a, d, hd, fun i hi ↦ ?_⟩
    by_contra hnot
    exact hn ⟨i, hi, mem_sdiff.mpr ⟨inside i hi, hnot⟩⟩

theorem OMA.diagonal_one_hole {k N : ℕ} (hk : 3 ≤ k) (hN : k ≤ N) :
    r k N ≤ N - 1 := by
  obtain ⟨H, hc, hit⟩ := OMA.extremal_holes (N := N) (by omega : 1 < k)
  obtain ⟨i, hi, hm⟩ := hit 1 1 (by omega) (fun i hi ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
  have hp := Finset.card_pos.mpr (show H.Nonempty from ⟨_, hm⟩)
  omega

theorem OMA.diagonal_two_holes {k N : ℕ} (hk : 3 ≤ k) (hN : 2 * k ≤ N) :
    r k N ≤ N - 2 := by
  obtain ⟨H, hc, hit⟩ := OMA.extremal_holes (N := N) (by omega : 1 < k)
  obtain ⟨i, hi, hm⟩ := hit 1 1 (by omega) (fun i hi ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
  obtain ⟨j, hj, hn⟩ := hit (k + 1) 1 (by omega) (fun j hj ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
  by_contra! hlarge
  have hsmall : H.card ≤ 1 := by omega
  have := Finset.card_le_one.mp hsmall _ hm _ hn
  omega

theorem OMA.diagonal_even_upper {k : ℕ} (hk : 3 ≤ k) (heven : Even k) :
    r k (2 * k - 1) ≤ 2 * k - 3 := by
  obtain ⟨H, hc, hit⟩ := OMA.extremal_holes (N := 2 * k - 1) (by omega : 1 < k)
  obtain ⟨i, hi, hm⟩ := hit 1 1 (by omega) (fun i hi ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
  obtain ⟨j, hj, hn⟩ := hit k 1 (by omega) (fun j hj ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
  obtain ⟨v, hv, ho⟩ := hit 1 2 (by omega) (fun v hv ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
  by_contra! hlarge
  have hsmall : H.card ≤ 1 := by omega
  have e₁ := Finset.card_le_one.mp hsmall _ hm _ hn
  have e₂ := Finset.card_le_one.mp hsmall _ hm _ ho
  obtain ⟨t, ht⟩ := heven
  omega

namespace DiagonalLower

open Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

lemma small_step {k a d : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a) (hd : 0 < d)
    (hend : a + (k - 1) * d ≤ 2 * k) : d = 1 ∨ d = 2 := by
  by_contra! h
  have hlarge : 3 ≤ d := by omega
  have hlower := Nat.mul_le_mul_left (k - 1) hlarge
  omega

lemma hits_middle_pair {k a d : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a) (hd : 0 < d)
    (hend : a + (k - 1) * d ≤ 2 * k) :
    ∃ i < k, a + i * d = k ∨ a + i * d = k + 1 := by
  rcases small_step hk ha hd hend with rfl | rfl
  · refine ⟨k - a, by omega, ?_⟩
    omega
  · refine ⟨(k + 1 - a) / 2, by omega, ?_⟩
    omega

theorem two_deleted {k N : ℕ} (hk : 3 ≤ k) (hN : N ≤ 2 * k) :
    N - 2 ≤ r k N := by
  let I := Finset.Icc 1 N
  let S := (I.erase k).erase (k + 1)
  have hsub : S ⊆ I := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    rintro ⟨a, d, hd, hall⟩
    have hstart : a ∈ I := hsub (by simpa using hall 0 (by omega))
    have ha := (Finset.mem_Icc.mp hstart).1
    have hend := (Finset.mem_Icc.mp (hsub (hall (k - 1) (by omega)))).2
    obtain ⟨i, hi, hit⟩ := hits_middle_pair hk ha hd (hend.trans hN)
    have hs := Finset.mem_erase.mp (hall i hi)
    rcases hit with hit | hit
    · exact (Finset.mem_erase.mp hs.2).1 hit
    · exact hs.1 hit
  have hmax : S.card ≤ r k N := card_le_maxCard hsub (free_of_noAP (by omega) hf)
  have h1 : I.card - 1 ≤ (I.erase k).card := Finset.pred_card_le_card_erase
  have h2 : (I.erase k).card - 1 ≤ S.card := Finset.pred_card_le_card_erase
  have hI : I.card = N := by simp [I, Nat.card_Icc]
  omega

theorem double_lower {k : ℕ} (hk : 3 ≤ k) : 2 * k - 2 ≤ r k (2 * k) :=
  two_deleted hk le_rfl

theorem pred_double_lower {k : ℕ} (hk : 3 ≤ k) : 2 * k - 3 ≤ r k (2 * k - 1) := by
  have h := two_deleted hk (show 2 * k - 1 ≤ 2 * k by omega)
  omega

theorem odd_pred_double_lower {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) :
    2 * k - 2 ≤ r k (2 * k - 1) := by
  let I := Finset.Icc 1 (2 * k - 1)
  let S := I.erase k
  have hsub : S ⊆ I := Finset.erase_subset _ _
  have hf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    rintro ⟨a, d, hd, hall⟩
    have hstart : a ∈ I := hsub (by simpa using hall 0 (by omega))
    have ha := (Finset.mem_Icc.mp hstart).1
    have hend := (Finset.mem_Icc.mp (hsub (hall (k - 1) (by omega)))).2
    have hh : a + (k - 1) * d ≤ 2 * k := by omega
    have hit : ∃ i < k, a + i * d = k := by
      rcases small_step hk ha hd hh with rfl | rfl
      · exact ⟨k - a, by omega, by omega⟩
      · obtain ⟨j, hj⟩ := ho
        exact ⟨j, by omega, by omega⟩
    obtain ⟨i, hi, heq⟩ := hit
    exact (Finset.mem_erase.mp (hall i hi)).1 heq
  have hmax : S.card ≤ r k (2 * k - 1) := card_le_maxCard hsub (free_of_noAP (by omega) hf)
  have he : I.card - 1 ≤ S.card := Finset.pred_card_le_card_erase
  have hI : I.card = 2 * k - 1 := by simp [I, Nat.card_Icc]
  omega

theorem one_deleted {k N : ℕ} (hk : 3 ≤ k) (hN : N ≤ 2 * k - 2) :
    N - 1 ≤ r k N := by
  let I := Finset.Icc 1 N
  let S := I.erase k
  have hsub : S ⊆ I := Finset.erase_subset _ _
  have hf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    rintro ⟨a, d, hd, hall⟩
    have hstart : a ∈ I := hsub (by simpa using hall 0 (by omega))
    have ha := (Finset.mem_Icc.mp hstart).1
    have hend := (Finset.mem_Icc.mp (hsub (hall (k - 1) (by omega)))).2
    have hsmall := small_step hk ha hd (show a + (k - 1) * d ≤ 2 * k by omega)
    rcases hsmall with rfl | rfl
    · have hne := (Finset.mem_erase.mp (hall (k - a) (by omega))).1
      omega
    · omega
  have hmax : S.card ≤ r k N := card_le_maxCard hsub (free_of_noAP (by omega) hf)
  have he : I.card - 1 ≤ S.card := Finset.pred_card_le_card_erase
  have hI : I.card = N := by simp [I, Nat.card_Icc]
  omega

lemma three_hole_spacing {k : ℕ} (hk : 5 ≤ k) :
    ∃ q : ℕ, q ≤ k ∧ k < 2 * q ∧ q % 2 = 1 ∧ q % 3 ≠ 0 := by
  by_cases h10 : k = 10
  · exact ⟨7, by omega, by omega, by decide, by decide⟩
  · refine ⟨6 * ((k + 1) / 6) - 1, ?_, ?_, ?_, ?_⟩ <;> omega

lemma hits_three_holes {k q a d : ℕ} (hk : 5 ≤ k) (hq : q ≤ k)
    (hwide : k < 2 * q) (hodd : q % 2 = 1) (hthree : q % 3 ≠ 0)
    (ha : 1 ≤ a) (hd : 0 < d) (hend : a + (k - 1) * d ≤ 3 * k) :
    ∃ i < k, a + i * d = k ∨ a + i * d = k + q ∨ a + i * d = k + 2 * q := by
  have hsmall : d = 1 ∨ d = 2 ∨ d = 3 := by
    by_contra! h
    have hlarge : 4 ≤ d := by omega
    have hlower := Nat.mul_le_mul_left (k - 1) hlarge
    omega
  let i₀ := (k - a) / d
  let i₁ := (k + q - a) / d
  let i₂ := (k + 2 * q - a) / d
  have pick : (i₀ < k ∧ a + i₀ * d = k) ∨ (i₁ < k ∧ a + i₁ * d = k + q) ∨
      (i₂ < k ∧ a + i₂ * d = k + 2 * q) := by
    dsimp only [i₀, i₁, i₂]
    rcases hsmall with rfl | rfl | rfl
    · omega
    · have hK : k % 2 = 0 ∨ k % 2 = 1 := by omega
      have hA : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hK with hK | hK <;> rcases hA with hA | hA <;> omega
    · have hK : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hQ : q % 3 = 1 ∨ q % 3 = 2 := by omega
      have hA : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases hK with hK | hK | hK <;> rcases hQ with hQ | hQ <;>
        rcases hA with rfl | rfl | rfl <;> omega
  rcases pick with ⟨hi, hit⟩ | ⟨hi, hit⟩ | ⟨hi, hit⟩
  · exact ⟨i₀, hi, Or.inl hit⟩
  · exact ⟨i₁, hi, Or.inr (Or.inl hit)⟩
  · exact ⟨i₂, hi, Or.inr (Or.inr hit)⟩

theorem three_deleted {k N : ℕ} (hk : 5 ≤ k) (hN : N ≤ 3 * k) :
    N - 3 ≤ r k N := by
  obtain ⟨q, hq, hw, ho, h3⟩ := three_hole_spacing hk
  let I := Finset.Icc 1 N
  let P := (I.erase k).erase (k + q)
  let S := P.erase (k + 2 * q)
  have hsub : S ⊆ I :=
    (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    rintro ⟨a, d, hd, hall⟩
    have hstart : a ∈ I := hsub (by simpa using hall 0 (by omega))
    have ha := (Finset.mem_Icc.mp hstart).1
    have hend := (Finset.mem_Icc.mp (hsub (hall (k - 1) (by omega)))).2
    obtain ⟨i, hi, hit⟩ := hits_three_holes hk hq hw ho h3 ha hd (hend.trans hN)
    have hc := Finset.mem_erase.mp (hall i hi)
    have hb := Finset.mem_erase.mp hc.2
    have h₀ := Finset.mem_erase.mp hb.2
    rcases hit with he | he | he
    · exact h₀.1 he
    · exact hb.1 he
    · exact hc.1 he
  have hmax : S.card ≤ r k N := card_le_maxCard hsub (free_of_noAP (by omega) hf)
  have h1 : I.card - 1 ≤ (I.erase k).card := Finset.pred_card_le_card_erase
  have h2 : (I.erase k).card - 1 ≤ P.card := Finset.pred_card_le_card_erase
  have h3 : P.card - 1 ≤ S.card := Finset.pred_card_le_card_erase
  have hI : I.card = N := by simp [I, Nat.card_Icc]
  omega

end DiagonalLower

open Erdos142 Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

namespace DiagonalMiddle

/-- Two holes, one of each parity, meet every k-AP up to 3k−3. -/
theorem lower {k N : ℕ} (hk : 3 ≤ k) (hlo : 2*k ≤ N) (hhi : N ≤ 3*k-3) :
    N - 2 ≤ r k N := by
  classical
  let b := if k % 2 = 0 then 2*k-1 else 2*k
  have hbmin : 2*k-1 ≤ b := by dsimp [b]; split <;> omega
  have hbmax : b ≤ 2*k := by dsimp [b]; split <;> omega
  have hbmod : b % 2 ≠ k % 2 := by dsimp [b]; split <;> omega
  have hbk : k < b := by dsimp [b]; split <;> omega
  have hbN : b ≤ N := by dsimp [b]; split <;> omega
  have hkI : k ∈ Icc 1 N := mem_Icc.mpr (by omega)
  have hbI : b ∈ (Icc 1 N).erase k :=
    mem_erase.mpr ⟨hbk.ne', mem_Icc.mpr (by omega)⟩
  let S := ((Icc 1 N).erase k).erase b
  have hcard : S.card = N-2 := by
    simp [S, card_erase_of_mem hbI, card_erase_of_mem hkI, Nat.card_Icc] <;> omega
  rw [← hcard]
  apply card_le_maxCard ((erase_subset _ _).trans (erase_subset _ _))
  apply free_of_noAP (by omega : 1 < k)
  rintro ⟨a,d,hd,hm⟩
  have bounds i (hi : i < k) : (1 ≤ a+i*d ∧ a+i*d ≤ N) ∧ a+i*d ≠ k ∧ a+i*d ≠ b := by
    have hh := mem_erase.mp (hm i hi)
    have hh' := mem_erase.mp hh.2
    exact ⟨mem_Icc.mp hh'.2, hh'.1, hh.1⟩
  have H0 := bounds 0 (by omega)
  have He := bounds (k-1) (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at H0
  have hdsmall : d ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left (k-1) h
    omega
  rcases (show d = 1 ∨ d = 2 by omega) with rfl|rfl
  · simp only [Nat.mul_one] at He
    by_cases h : a ≤ k
    · have := (bounds (k-a) (by omega)).2.1
      omega
    · have : b-a < k := by omega
      have := (bounds (b-a) this).2.2
      omega
  · by_cases h : a % 2 = k % 2
    · have := (bounds ((k-a)/2) (by omega)).2.1
      omega
    · have hi : (b-a)/2 < k := by omega
      have := (bounds ((b-a)/2) hi).2.2
      omega

end DiagonalMiddle

open Erdos142 Finset

/-- With at most two holes, unit-step windows constrain their positions, and progressions
with steps two and three constrain their residues. -/
theorem OMA.diagonal_two_hole_obstruction {k N : ℕ} (hk : 3 ≤ k) (hN : 3 * k - 2 ≤ N)
    (hr : N - 3 < r k N) :
    ∃ x y : ℕ, x ≤ k ∧ N - k + 1 ≤ y ∧ y ≤ x + k ∧
      x % 2 ≠ y % 2 ∧ (x % 3 = 1 ∨ y % 3 = 1) ∧
      (3 * k - 1 ≤ N → x % 3 = 2 ∨ y % 3 = 2) := by
  obtain ⟨H, hc, hit⟩ := OMA.extremal_holes (N := N) (by omega : 1 < k)
  have hsmall : H.card ≤ 2 := by omega
  obtain ⟨i, hi, hfirst⟩ := hit 1 1 (by omega) (fun t ht ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
  obtain ⟨j, hj, hlast⟩ := hit (N - k + 1) 1 (by omega)
    (fun t ht ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
  let x := 1 + i * 1
  let y := N - k + 1 + j * 1
  have hx : x ≤ k := by dsimp [x]; omega
  have hy : N - k + 1 ≤ y := by dsimp [y]; omega
  have hne : x ≠ y := by omega
  have hpair : ({x, y} : Finset ℕ) ⊆ H := by
    intro z hz
    rcases Finset.mem_insert.mp hz with he | he
    · rw [he]
      exact hfirst
    · rw [Finset.mem_singleton.mp he]
      exact hlast
  have heq : ({x, y} : Finset ℕ) = H :=
    eq_of_subset_of_card_le hpair (by rwa [Finset.card_pair hne])
  have cover {z : ℕ} (hz : z ∈ H) : z = x ∨ z = y := by simpa [← heq] using hz
  obtain ⟨t, ht, htH⟩ := hit (x + 1) 1 (by omega)
    (fun t ht ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
  have hgap : y ≤ x + k := by have := cover htH; omega
  have residue (a d : ℕ) (hd : 0 < d) (hfit : ∀ t < k, a + t * d ∈ Icc 1 N) :
      x % d = a % d ∨ y % d = a % d := by
    obtain ⟨t, ht, hmem⟩ := hit a d hd hfit
    rcases cover hmem with he | he
    · left
      rw [← he]
      simp
    · right
      rw [← he]
      simp
  have r₁ := residue 1 2 (by omega) (fun t ht ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
  have r₂ := residue 2 2 (by omega) (fun t ht ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
  have r₃ := residue 1 3 (by omega) (fun t ht ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
  refine ⟨x, y, hx, hy, hgap, by omega, by omega, ?_⟩
  intro hroom
  have := residue 2 3 (by omega) (fun t ht ↦ mem_Icc.mpr ⟨by omega, by omega⟩)
  omega

theorem OMA.diagonal_3k_sub_two_upper {k : ℕ} (hk : 3 ≤ k)
    (hres : k % 6 ≠ 1 ∧ k % 6 ≠ 4 ∧ k % 6 ≠ 5) :
    r k (3 * k - 2) ≤ 3 * k - 5 := by
  by_contra! hbig
  obtain ⟨x, y, hx, hy, hgap, hpar, hmod, _⟩ :=
    OMA.diagonal_two_hole_obstruction hk (le_refl (3 * k - 2)) (by omega)
  have hcases : (x = k - 1 ∧ y = 2 * k - 1) ∨
      (x = k ∧ y = 2 * k - 1) ∨ (x = k ∧ y = 2 * k) := by omega
  have hdiv := Nat.mod_add_div k 6
  have hbad : k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 3 := by omega
  rcases hcases with ⟨he, hf⟩ | ⟨he, hf⟩ | ⟨he, hf⟩ <;>
    rcases hbad with hr | hr | hr <;> omega

theorem OMA.diagonal_3k_sub_one_upper {k : ℕ} (hk : 3 ≤ k)
    (hres : k % 6 ≠ 1 ∧ k % 6 ≠ 5) :
    r k (3 * k - 1) ≤ 3 * k - 4 := by
  by_contra! hbig
  obtain ⟨x, y, hx, hy, hgap, hpar, hmod, hlast⟩ :=
    OMA.diagonal_two_hole_obstruction (N := 3 * k - 1) hk (by omega) (by omega)
  have hm := hlast (by omega)
  have : x = k := by omega
  have : y = 2 * k := by omega
  have hdiv := Nat.mod_add_div k 6
  have hbad : k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 := by omega
  rcases hbad with hr | hr | hr | hr <;> omega

theorem OMA.diagonal_three_holes {k N : ℕ} (hk : 3 ≤ k) (hN : 3 * k ≤ N) :
    r k N ≤ N - 3 := by
  by_contra! hbig
  obtain ⟨x, y, hx, hy, hgap, _⟩ := OMA.diagonal_two_hole_obstruction hk (by omega) hbig
  omega

namespace DiagonalSharpLower

open Erdos142 Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

/-- A point in the same residue class as the start and within the two open
extensions of the progression belongs to the progression. -/
lemma hit_at {a z d k : ℕ} (hstart : a < z + d) (hspan : z < a + k * d)
    (hres : a ≡ z [MOD d]) : ∃ i < k, a + i * d = z := by
  obtain ⟨i, he⟩ := (Nat.modEq_iff_exists_eq_add (hres.le_of_lt_add hstart)).mp hres
  refine ⟨i, ?_, by simpa [Nat.mul_comm] using he.symm⟩
  by_contra! h
  have hmul := Nat.mul_le_mul_left d h
  rw [he, Nat.mul_comm k d] at hspan
  omega

/-- The two holes are (k,2k) in the two odd classes, and (k,2k−1)
in residue class four, where the latter construction uses one fewer point. -/
lemma hit_pair {a d k N b : ℕ} (hk : 4 ≤ k) (ha : 0 < a) (hd : 0 < d)
    (hend : a + (k - 1) * d ≤ N)
    (hcase : (b = 2 * k ∧ N ≤ 3 * k - 1 ∧ (k % 6 = 1 ∨ k % 6 = 5)) ∨
      (b = 2 * k - 1 ∧ N ≤ 3 * k - 2 ∧ k % 6 = 4)) :
    ∃ i < k, a + i * d = k ∨ a + i * d = b := by
  have hn : N ≤ 3 * k - 1 := by rcases hcase with h | h <;> omega
  have hb : 2 * k - 1 ≤ b ∧ b ≤ 2 * k := by rcases hcase with h | h <;> omega
  have hlast : N < b + k := by rcases hcase with h | h <;> omega
  have hdsmall : d ≤ 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left (k - 1) h
    omega
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl
  · simp only [Nat.mul_one] at hend ⊢
    by_cases h : a ≤ k
    · exact ⟨k - a, by omega, Or.inl (by omega)⟩
    · exact ⟨b - a, by omega, Or.inr (by omega)⟩
  · have hp : k % 2 ≠ b % 2 := by
      rcases hcase with ⟨rfl, _, h | h⟩ | ⟨rfl, _, h⟩ <;> omega
    by_cases h : a % 2 = k % 2
    · obtain ⟨i, hi, e⟩ := hit_at (k := k) (d := 2) (by omega : a < k + 2)
        (by omega : k < a + k * 2) h
      exact ⟨i, hi, Or.inl e⟩
    · have hbpar : a % 2 = b % 2 := by omega
      obtain ⟨i, hi, e⟩ := hit_at (k := k) (d := 2) (by omega : a < b + 2)
        (by omega : b < a + k * 2) hbpar
      exact ⟨i, hi, Or.inr e⟩
  · have hr : a % 3 = k % 3 ∨ a % 3 = b % 3 := by
      rcases hcase with ⟨rfl, hN, h | h⟩ | ⟨rfl, hN, h⟩ <;> omega
    rcases hr with h | h
    · obtain ⟨i, hi, e⟩ := hit_at (k := k) (d := 3) (by omega : a < k + 3)
        (by omega : k < a + k * 3) h
      exact ⟨i, hi, Or.inl e⟩
    · obtain ⟨i, hi, e⟩ := hit_at (k := k) (d := 3) (by omega : a < b + 3)
        (by omega : b < a + k * 3) h
      exact ⟨i, hi, Or.inr e⟩

theorem pair_lower {k N b : ℕ} (hk : 4 ≤ k)
    (hcase : (b = 2 * k ∧ N ≤ 3 * k - 1 ∧ (k % 6 = 1 ∨ k % 6 = 5)) ∨
      (b = 2 * k - 1 ∧ N ≤ 3 * k - 2 ∧ k % 6 = 4)) :
    N - 2 ≤ r k N := by
  let I := Icc 1 N
  let S := (I.erase k).erase b
  have hsub : S ⊆ I := (erase_subset _ _).trans (erase_subset _ _)
  have hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    rintro ⟨a, d, hd, hall⟩
    have hstart : a ∈ I := hsub (by simpa using hall 0 (by omega))
    have hend := (mem_Icc.mp (hsub (hall (k - 1) (by omega)))).2
    obtain ⟨i, hi, e⟩ := hit_pair hk (mem_Icc.mp hstart).1 hd hend hcase
    have hmem := mem_erase.mp (hall i hi)
    rcases e with e | e
    · exact (mem_erase.mp hmem.2).1 e
    · exact hmem.1 e
  have hmax : S.card ≤ r k N := card_le_maxCard hsub (free_of_noAP (by omega) hfree)
  have h₁ : I.card - 1 ≤ (I.erase k).card := pred_card_le_card_erase
  have h₂ : (I.erase k).card - 1 ≤ S.card := pred_card_le_card_erase
  have hcard : I.card = N := by simp [I, Nat.card_Icc]
  omega

theorem one_short {k : ℕ} (hk : 4 ≤ k) (hc : k % 6 = 1 ∨ k % 6 = 5) :
    3 * k - 3 ≤ r k (3 * k - 1) := by
  have h := pair_lower hk (b := 2 * k) (N := 3 * k - 1) (Or.inl ⟨rfl, le_rfl, hc⟩)
  omega

theorem two_short {k : ℕ} (hk : 4 ≤ k) (hc : k % 6 = 1 ∨ k % 6 = 4 ∨ k % 6 = 5) :
    3 * k - 4 ≤ r k (3 * k - 2) := by
  rcases hc with h | h | h
  · have h' := pair_lower hk (b := 2 * k) (N := 3 * k - 2) (Or.inl ⟨rfl, by omega, Or.inl h⟩)
    omega
  · have h' := pair_lower hk (b := 2 * k - 1) (N := 3 * k - 2) (Or.inr ⟨rfl, le_rfl, h⟩)
    omega
  · have h' := pair_lower hk (b := 2 * k) (N := 3 * k - 2) (Or.inl ⟨rfl, by omega, Or.inr h⟩)
    omega

end DiagonalSharpLower

open Erdos142

namespace DiagonalTheorems

/-- First interval length at which two deleted points cannot meet every k-AP. -/
def twoHoleThreshold (k : ℕ) : ℕ :=
  if k % 6 = 1 ∨ k % 6 = 5 then 3*k
  else if k % 6 = 4 then 3*k-1 else 3*k-2

theorem one_hole_range {k N : ℕ} (hk : 3 ≤ k) (hlo : k ≤ N) (hhi : N ≤ 2*k-2) :
    r k N = N-1 :=
  le_antisymm (OMA.diagonal_one_hole hk hlo) (DiagonalLower.one_deleted hk hhi)

theorem first_boundary {k : ℕ} (hk : 3 ≤ k) :
    r k (2*k-1) = if Even k then 2*k-3 else 2*k-2 := by
  split
  next he => exact le_antisymm (OMA.diagonal_even_upper hk he) (DiagonalLower.pred_double_lower hk)
  next he =>
    have hodd := (Nat.even_or_odd k).resolve_left he
    have hu := OMA.diagonal_one_hole hk (show k ≤ 2*k-1 by omega)
    exact le_antisymm (by omega) (DiagonalLower.odd_pred_double_lower hk hodd)

theorem middle {k N : ℕ} (hk : 3 ≤ k) (hlo : 2*k ≤ N) (hhi : N ≤ 3*k-3) :
    r k N = N-2 :=
  le_antisymm (OMA.diagonal_two_holes hk hlo) (DiagonalMiddle.lower hk hlo hhi)

/-- The congruence classification holds for every k≥4, without an upper bound on N. -/
theorem two_hole_range {k N : ℕ} (hk : 4 ≤ k) (hN : 2*k ≤ N) :
    N-2 ≤ r k N ↔ N < twoHoleThreshold k := by
  have hk3 : 3 ≤ k := by omega
  by_cases far : 3*k ≤ N
  · have hu := OMA.diagonal_three_holes hk3 far
    have ht : twoHoleThreshold k ≤ 3*k := by unfold twoHoleThreshold; split <;> (try split) <;> omega
    omega
  by_cases mid : N ≤ 3*k-3
  · have hh := DiagonalMiddle.lower hk3 hN mid
    have ht : 3*k-2 ≤ twoHoleThreshold k := by unfold twoHoleThreshold; split <;> (try split) <;> omega
    omega
  rcases (show N=3*k-1 ∨ N=3*k-2 by omega) with rfl|rfl
  · by_cases hr : k%6=1 ∨ k%6=5
    · have hh := DiagonalSharpLower.one_short hk hr
      simp [twoHoleThreshold, hr]; omega
    · have hh := OMA.diagonal_3k_sub_one_upper hk3 (by tauto)
      unfold twoHoleThreshold; rw [if_neg hr]; split <;> omega
  · by_cases hr : k%6=1 ∨ k%6=4 ∨ k%6=5
    · have hh := DiagonalSharpLower.two_short hk hr
      unfold twoHoleThreshold; split <;> (try split) <;> omega
    · have hh := OMA.diagonal_3k_sub_two_upper hk3 (by tauto)
      unfold twoHoleThreshold; split <;> (try split) <;> omega

/-- Exact extremal sizes on the full interval from 2k to 3k. -/
theorem exact_between {k N : ℕ} (hk : 5 ≤ k) (hlo : 2*k ≤ N) (hhi : N ≤ 3*k) :
    r k N = N - (if N < twoHoleThreshold k then 2 else 3) := by
  have hiff := two_hole_range (by omega : 4 ≤ k) hlo
  have hu := OMA.diagonal_two_holes (by omega : 3 ≤ k) hlo
  have hl := DiagonalLower.three_deleted hk hhi
  split <;> omega

example : twoHoleThreshold 4 = 11 ∧ twoHoleThreshold 9 = 25 := by decide

end DiagonalTheorems

namespace TinyEndpoint

open Erdos142 Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

lemma upper_by_certificate {k N t : ℕ} (hk : 1 < k)
    (cert : ∀ U ∈ (Icc 1 N).powersetCard (t + 1),
      ∃ a ∈ Icc 1 N, ∃ d ∈ Icc 1 (N / (k - 1)), ∀ i ∈ range k, a + i * d ∈ U) :
    r k N ≤ t := by
  obtain ⟨S, hS, hf, hc⟩ := extremizer hk N
  by_contra! bad
  obtain ⟨U, hU, hcard⟩ := exists_subset_card_eq (s := S) (n := t + 1) (by omega)
  obtain ⟨a, _, d, hd, hterms⟩ := cert U (mem_powersetCard.mpr ⟨hU.trans hS, hcard⟩)
  exact no_positive_step hk hf ⟨a, d, (mem_Icc.mp hd).1,
    fun i hi => hU (hterms i (mem_range.mpr hi))⟩

lemma lower_by_certificate {k N t : ℕ} (hk : 1 < k) (S : Finset ℕ)
    (hS : S ⊆ Icc 1 N) (hc : t ≤ S.card)
    (cert : ¬ ∃ a ∈ S, ∃ d ∈ Icc 1 N, ∀ i ∈ range k, a + i * d ∈ S) :
    t ≤ r k N := by
  apply hc.trans (card_le_maxCard hS (free_of_noAP hk ?_))
  rintro ⟨a, d, hd, hall⟩
  have hstart : a ∈ S := by simpa using hall 0 (by omega)
  have hterm : a + d ∈ S := by simpa using hall 1 hk
  have hupper := (mem_Icc.mp (hS hterm)).2
  exact cert ⟨a, hstart, d, mem_Icc.mpr ⟨hd, by omega⟩,
    fun i hi => hall i (mem_range.mp hi)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem four_twelve : r 4 12 = 8 := by
  apply le_antisymm
  · exact upper_by_certificate (by decide) (by decide)
  · exact lower_by_certificate (by decide) {1, 2, 3, 5, 6, 8, 9, 10}
      (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem three_nine : r 3 9 = 5 := by
  apply le_antisymm
  · exact upper_by_certificate (by decide) (by decide)
  · exact lower_by_certificate (by decide) {1, 2, 6, 7, 9}
      (by decide) (by decide) (by decide)

end TinyEndpoint

open Erdos142 Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

namespace MixedColoring

/-- A coloring of the interval avoiding a length-`k` progression in color zero
and a length-two progression in either of the other colors. -/
def Avoids (k N : ℕ) (color : ℕ → Fin 3) : Prop :=
  (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
    a + i * d ∈ Icc 1 N ∧ color (a + i * d) = 0) ∧
  ((Icc 1 N).filter (fun n => color n = 1)).card ≤ 1 ∧
  ((Icc 1 N).filter (fun n => color n = 2)).card ≤ 1

private lemma cover_by_pair {H : Finset ℕ} (hc : H.card ≤ 2) :
    ∃ x y : ℕ, ∀ n ∈ H, n = x ∨ n = y := by
  by_cases hzero : H = ∅
  · exact ⟨0, 0, by simp [hzero]⟩
  by_cases hone : H.card ≤ 1
  · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hzero
    exact ⟨x, x, fun n hn => Or.inl (card_le_one.mp hone n hn x hx)⟩
  obtain ⟨x, y, _, rfl⟩ := card_eq_two.mp (show H.card = 2 by omega)
  exact ⟨x, y, fun n hn => by simpa using hn⟩

/-- Deleting at most two points is equivalent to using two singleton colors. -/
theorem coloring_iff {k N : ℕ} (hk : 1 < k) :
    N - 2 ≤ r k N ↔ ∃ color : ℕ → Fin 3, Avoids k N color := by
  constructor
  · intro hbound
    obtain ⟨H, hcard, hit⟩ := OMA.extremal_holes (N := N) hk
    obtain ⟨x, y, hpair⟩ := cover_by_pair (show H.card ≤ 2 by omega)
    let color (n : ℕ) : Fin 3 := if n = x then 1 else if n = y then 2 else 0
    have single₁ (n : ℕ) (hn : color n = 1) : n = x := by
      dsimp only [color] at hn
      split_ifs at hn with hx hy
      · exact hx
      · exact ((by decide : (2 : Fin 3) ≠ 1) hn).elim
      · exact ((by decide : (0 : Fin 3) ≠ 1) hn).elim
    have single₂ (n : ℕ) (hn : color n = 2) : n = y := by
      dsimp only [color] at hn
      split_ifs at hn with hx hy
      · exact ((by decide : (1 : Fin 3) ≠ 2) hn).elim
      · exact hy
      · exact ((by decide : (0 : Fin 3) ≠ 2) hn).elim
    refine ⟨color, ?_, ?_, ?_⟩
    · rintro ⟨a, d, hd, hall⟩
      obtain ⟨i, hi, hm⟩ := hit a d hd (fun i hi => (hall i hi).1)
      have hz := (hall i hi).2
      dsimp only [color] at hz
      split_ifs at hz with hx hy
      · exact (by decide : (1 : Fin 3) ≠ 0) hz
      · exact (by decide : (2 : Fin 3) ≠ 0) hz
      · exact (hpair _ hm).elim hx hy
    · exact card_le_one.mpr fun n hn m hm =>
        (single₁ n (mem_filter.mp hn).2).trans (single₁ m (mem_filter.mp hm).2).symm
    · exact card_le_one.mpr fun n hn m hm =>
        (single₂ n (mem_filter.mp hn).2).trans (single₂ m (mem_filter.mp hm).2).symm
  · rintro ⟨color, hfree, h₁, h₂⟩
    let I := Icc 1 N
    let fiber (b : Fin 3) := I.filter (fun n => color n = b)
    have hsub : fiber 0 ⊆ I := filter_subset _ _
    have hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ fiber 0 := by
      rintro ⟨a, d, hd, hall⟩
      exact hfree ⟨a, d, hd, fun i hi => mem_filter.mp (hall i hi)⟩
    have hmax : (fiber 0).card ≤ r k N := card_le_maxCard hsub (free_of_noAP hk hno)
    have hsum : I.card = ∑ b : Fin 3, (fiber b).card :=
      card_eq_sum_card_fiberwise (f := color) (t := univ) (fun _ _ => mem_univ _)
    rw [Fin.sum_univ_three] at hsum
    have hcard : I.card = N := by simp [I, Nat.card_Icc]
    change (fiber 1).card ≤ 1 at h₁
    change (fiber 2).card ≤ 1 at h₂
    omega

/-- The mixed van der Waerden threshold for lengths `k, 2, 2`. -/
theorem exists_coloring_iff {k N : ℕ} (hk : 4 ≤ k) :
    (∃ color : ℕ → Fin 3, Avoids k N color) ↔ N < DiagonalTheorems.twoHoleThreshold k := by
  rw [← coloring_iff (by omega : 1 < k)]
  by_cases hN : 2 * k ≤ N
  · exact DiagonalTheorems.two_hole_range hk hN
  · have hr := DiagonalLower.two_deleted (k := k) (N := N) (by omega) (by omega)
    have hlt : N < DiagonalTheorems.twoHoleThreshold k := by
      unfold DiagonalTheorems.twoHoleThreshold
      split <;> (try split) <;> omega
    exact ⟨fun _ => hlt, fun _ => hr⟩

theorem least_forcing_length {k : ℕ} (hk : 4 ≤ k) :
    IsLeast {N : ℕ | ¬ ∃ color : ℕ → Fin 3, Avoids k N color}
      (DiagonalTheorems.twoHoleThreshold k) := by
  constructor
  · exact fun h => (lt_irrefl _) ((exists_coloring_iff hk).mp h)
  · intro N hN
    exact le_of_not_gt (fun h => hN ((exists_coloring_iff hk).mpr h))

end MixedColoring

open Erdos142 Finset

theorem OMA.disjoint_interval_upper {k N : ℕ} (hk : 1 < k) :
    r k N ≤ N - N / k := by
  classical
  obtain ⟨H, hcard, hit⟩ := OMA.extremal_holes (N := N) hk
  have block (j : Fin (N / k)) :
      ∃ x ∈ H, j.val * k < x ∧ x ≤ (j.val + 1) * k := by
    have hend : (j.val + 1) * k ≤ N :=
      (Nat.mul_le_mul_right k (Nat.succ_le_of_lt j.isLt)).trans (Nat.div_mul_le_self N k)
    rw [Nat.succ_mul] at hend
    obtain ⟨i, hi, hmissing⟩ := hit (j.val * k + 1) 1 (by decide) (by
      intro i hi
      exact mem_Icc.mpr ⟨by omega, by omega⟩)
    refine ⟨j.val * k + 1 + i * 1, hmissing, by omega, ?_⟩
    rw [Nat.succ_mul]
    omega
  choose f hfmem hflow hfhi using block
  have hinj : Function.Injective f := by
    intro j l he
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hjl | hlj
    · have hu := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hjl)
      exact (not_lt_of_ge ((hfhi j).trans hu)) (by simpa [he] using hflow l)
    · have hu := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hlj)
      exact (not_lt_of_ge ((hfhi l).trans hu)) (by simpa [he] using hflow j)
  have hsub : univ.image f ⊆ H := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact hfmem j
  have hs := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hs
  omega

/-!
The residue-class construction in Landman, Robertson and Culver, Some New Exact van der
Waerden Numbers, Section 3, Part I (arXiv:math/0507019), uses the
fact that a progression with invertible step meets every class modulo its length.
Here the deleted multiples can have any period no greater than the progression length.
-/

open Erdos142 Finset OMA.R_Erdos142_erdos_142_variants_lower_R2
  OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

theorem OMA.coprime_progression_multiple {q : ℕ} (hq : 0 < q) (a d : ℕ)
    (hc : Nat.Coprime d q) : ∃ i < q, q ∣ a + i * d := by
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let z : ZMod q := -(a : ZMod q) * (d : ZMod q)⁻¹
  refine ⟨z.val, z.val_lt, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  dsimp [z]
  rw [mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hc)]
  simp

theorem OMA.coprime_sieve_lower {k N q : ℕ} (hk : 1 < k) (hq : 0 < q) (hqk : q ≤ k)
    (hc : ∀ d : ℕ, 0 < d → 1 + (k - 1) * d ≤ N → Nat.Coprime d q) :
    N - N / q ≤ r k N := by
  let I := Ioc 0 N
  let M := I.filter (fun x ↦ q ∣ x)
  let S := I \ M
  have hcard : S.card = N - N / q := by
    change ((Ioc 0 N) \ (Ioc 0 N).filter (fun x ↦ q ∣ x)).card = N - N / q
    rw [card_sdiff_of_subset (filter_subset _ _), Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc] <;> simp
  have hS : S ⊆ Icc 1 N := by
    intro x hx
    exact mem_Icc.mpr (mem_Ioc.mp (mem_sdiff.mp hx).1)
  rw [← hcard]
  apply card_le_maxCard hS (free_of_noAP hk ?_)
  rintro ⟨a, d, hd, hmem⟩
  have hfirst := (mem_Icc.mp (hS (hmem 0 (by omega)))).1
  have hlast := (mem_Icc.mp (hS (hmem (k - 1) (by omega)))).2
  obtain ⟨i, hi, hdiv⟩ := OMA.coprime_progression_multiple hq a d (hc d hd (by omega))
  obtain ⟨hin, hout⟩ := mem_sdiff.mp (hmem i (lt_of_lt_of_le hi hqk))
  exact hout (mem_filter.mpr ⟨hin, hdiv⟩)

theorem OMA.coprime_window_exact {k N : ℕ} (hk : 1 < k)
    (hc : ∀ d : ℕ, 0 < d → 1 + (k - 1) * d ≤ N → Nat.Coprime d k) :
    r k N = N - N / k :=
  le_antisymm (OMA.disjoint_interval_upper hk)
    (OMA.coprime_sieve_lower hk (by omega) le_rfl hc)

theorem OMA.prime_window_exact {k N : ℕ} (hp : k.Prime) (hN : N ≤ k * (k - 1)) :
    r k N = N - N / k := by
  apply OMA.coprime_window_exact hp.one_lt
  intro d hd hfits
  have hdk : d < k := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_left (k - 1) hle
    rw [Nat.mul_comm k (k - 1)] at hN
    omega
  exact (hp.coprime_iff_not_dvd.mpr
    (fun hdiv ↦ (Nat.not_le_of_lt hdk) (Nat.le_of_dvd hd hdiv))).symm

open Erdos142

namespace BoundedRatio

/-- A modulus just below k, coprime to every possible positive common difference. -/
theorem good_modulus {t k : ℕ} (ht : 0 < t) (hk : (t+1) * t.factorial ≤ k) :
    ∃ q : ℕ, 0 < q ∧ q ≤ k ∧ t * (k-q) < q ∧
      ∀ d : ℕ, 0 < d → 1 + (k-1)*d ≤ t*k → Nat.Coprime d q := by
  let s := t.factorial
  have hs : 0 < s := Nat.factorial_pos _
  have htk : t < k := by
    have := Nat.mul_le_mul_left (t+1) hs
    simpa [s] using (show t+1 ≤ k by nlinarith [hk, Nat.mul_le_mul_left (t+1) hs])
  let q := 1 + s * ((k-1)/s)
  have hdiv := Nat.mod_add_div (k-1) s
  have hrem := Nat.mod_lt (k-1) hs
  have hqk : q ≤ k := by dsimp [q]; omega
  have herr : k-q < s := by dsimp [q]; omega
  have hqpos : 0 < q := by dsimp [q]; omega
  have hspacing : t * (k-q) < q := by
    have hab := Nat.mul_lt_mul_of_pos_left herr ht
    have : t*s < q := by
      change (t+1)*s ≤ k at hk
      rw [Nat.add_mul, one_mul] at hk
      omega
    omega
  refine ⟨q,hqpos,hqk,hspacing,?_⟩
  intro d hd hspan
  have hdt : d ≤ t := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (k-1) h
    have heq : (k-1)*(t+1) + t+1 = k*t + k := by
      calc
        _ = (k-1+1)*(t+1) := by ring
        _ = k*t + k := by rw [show k-1+1=k by omega]; ring
    nlinarith [hh, heq, Nat.mul_comm t k]
  obtain ⟨v,hv⟩ := Nat.dvd_factorial hd hdt
  dsimp [q,s]
  rw [show t.factorial * ((k-1)/t.factorial) =
      d * (v*((k-1)/t.factorial)) by rw [← Nat.mul_assoc, ← hv]]
  exact (Nat.coprime_add_mul_left_right d 1 _).mpr (Nat.coprime_one_right _)

/-- At a fixed positive integer ratio, sufficiently long progressions give the
largest possible extremal size permitted by the disjoint consecutive runs. -/
theorem exact_multiple {t k : ℕ} (ht : 0 < t) (hk : (t+1)*t.factorial ≤ k) :
    r k (t*k) = t*k - t := by
  obtain ⟨q,hq,hqk,hspace,hcop⟩ := good_modulus ht hk
  have hs := Nat.factorial_pos t
  have hk1 : 1 < k := by nlinarith [Nat.mul_le_mul_left (t+1) hs]
  have hcount : (t*k)/q = t := by
    have hlo : t*q ≤ t*k := Nat.mul_le_mul_left t hqk
    have hhi : t*k < (t+1)*q := by
      rw [Nat.mul_sub_left_distrib] at hspace
      rw [Nat.add_mul,one_mul]
      omega
    exact le_antisymm (by simpa [Nat.lt_succ_iff] using (Nat.div_lt_iff_lt_mul hq).mpr hhi)
      ((Nat.le_div_iff_mul_le hq).mpr hlo)
  have hlow := OMA.coprime_sieve_lower (N := t*k) hk1 hq hqk hcop
  rw [hcount] at hlow
  have hup := OMA.disjoint_interval_upper (N := t*k) hk1
  simpa [Nat.mul_div_cancel _ (show 0<k by omega)] using le_antisymm (by simpa [Nat.mul_div_cancel _ (show 0<k by omega)] using hup) hlow

/-- Over an entire bounded ratio range, the count of holes forced by disjoint
intervals is accurate to at most one. -/
theorem within_one {t k N : ℕ} (ht : 0 < t) (hk : (t+1)*t.factorial ≤ k) (hN : N ≤ t*k) :
    N - N/k - 1 ≤ r k N ∧ r k N ≤ N - N/k := by
  obtain ⟨q,hq,hqk,hspace,hcop⟩ := good_modulus ht hk
  have hs := Nat.factorial_pos t
  have hk1 : 1 < k := by nlinarith [Nat.mul_le_mul_left (t+1) hs]
  have hk0 : 0 < k := by omega
  refine ⟨?_,OMA.disjoint_interval_upper hk1⟩
  have hl := OMA.coprime_sieve_lower (N := N) hk1 hq hqk (fun d hd hspan ↦ hcop d hd (hspan.trans hN))
  by_cases he : N = t*k
  · rw [he, exact_multiple ht hk, Nat.mul_div_cancel _ hk0]; omega
  have ht' : N/k < t := (Nat.div_lt_iff_lt_mul hk0).2 (by omega)
  have hprod : (N/k+1) * (k-q) ≤ t * (k-q) := Nat.mul_le_mul_right _ ht'
  have hsN : N < (N/k+1)*k := (Nat.div_lt_iff_lt_mul hk0).1 (Nat.lt_succ_self _)
  have hq' : N/q < N/k + 2 := by
    apply (Nat.div_lt_iff_lt_mul hq).2
    calc
      N < (N/k+1)*k := hsN
      _ = (N/k+1)*q + (N/k+1)*(k-q) := by rw [← Nat.mul_add, show q+(k-q)=k by omega]
      _ < (N/k+1)*q + q := Nat.add_lt_add_left (hprod.trans_lt hspace) _
      _ = (N/k+2)*q := by ring
  omega

end BoundedRatio
