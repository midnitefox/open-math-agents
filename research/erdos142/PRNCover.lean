import PRNExtraction
import Mathlib

/-! Finite covers by three-term-progression-free sets, from hereditary extraction and dyadic decay. -/



/- Asymptotic cost of the finite PRN extraction cover. The factor 131584 is
    the reciprocal constant in the extraction estimate. The dyadic factor
    counts the rounds used to cover a support of size M. -/

namespace PRNCoverRange

open Filter Real

noncomputable def kcost (M : ℕ) : ℕ :=
  ⌈131584 * (2:ℝ)^(2*sqrt (2*logb 2 (max 2 (M:ℝ))))⌉₊

noncomputable def qcost (M : ℕ) : ℕ := 4*kcost M*(Nat.log 2 M+2)

/-- The square of the cover cost is eventually bounded by every positive power. -/
theorem eventually_qcost_sq_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, (qcost M : ℝ)^2 ≤ (M:ℝ)^ε := by
  let δ := ε/6
  let F := 1/(δ*log 2)+2
  let K := 4*131585*F
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlog2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have htL : Tendsto (fun M : ℕ => logb 2 (M:ℝ)) atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  have htP : Tendsto (fun M : ℕ => (M:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ), htL.eventually_ge_atTop (8/δ^2),
    htP.eventually_ge_atTop K] with M hM hcut hbig
  let L := logb 2 (M:ℝ)
  let Y := (M:ℝ)^δ
  have hM2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hpos : 0 < (M:ℝ) := by linarith
  have hL : 0 ≤ L := (logb_nonneg_iff (by norm_num : (1:ℝ)<2) hpos).2 (by linarith)
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith : (1:ℝ) ≤ M) hδ.le
  have hY0 : 0 ≤ Y := by linarith
  have hlarge : 8 ≤ L*δ^2 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hcut
  have hroot : sqrt (2*L) ≤ δ*L/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right hlarge hL]
  have hg : (2:ℝ)^(2*sqrt (2*L)) ≤ Y := calc
    (2:ℝ)^(2*sqrt (2*L)) ≤ (2:ℝ)^(L*δ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hroot])
    _ = Y := by
      rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        show (2:ℝ)^L = (M:ℝ) from Real.rpow_logb (by norm_num) (by norm_num) hpos]
  have hk : (kcost M:ℝ) ≤ 131585*Y := calc
    (kcost M:ℝ) ≤ 131584 * (2:ℝ)^(2*sqrt (2*L))+1 := by
      unfold kcost
      rw [max_eq_right hM2]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ 131585*Y := by linarith only [hg,hY]
  have hfloor : (Nat.log 2 M:ℝ) ≤ L := by simpa [L] using Real.natLog_le_logb M 2
  have hlog : L ≤ Y/(δ*log 2) := calc
    log (M:ℝ)/log 2 ≤ (Y/δ)/log 2 := div_le_div_of_nonneg_right (Real.log_le_rpow_div hpos.le hδ) hlog2.le
    _ = Y/(δ*log 2) := div_div _ _ _
  have hfactor : (Nat.log 2 M:ℝ)+2 ≤ F*Y := calc
    _ ≤ Y/(δ*log 2) + 2*Y := by linarith only [hfloor,hlog,hY]
    _ = F*Y := by dsimp [F]; ring
  have hq : (qcost M:ℝ) ≤ K*Y^2 := calc
    (qcost M:ℝ) = 4*(kcost M:ℝ)*((Nat.log 2 M:ℝ)+2) := by simp [qcost]
    _ ≤ 4*(131585*Y)*(F*Y) := mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num))
      hfactor (by positivity) (by positivity)
    _ = K*Y^2 := by dsimp [K]; ring
  have hq3 : (qcost M:ℝ) ≤ Y^3 := calc
    (qcost M:ℝ) ≤ K*Y^2 := hq
    _ ≤ Y*Y^2 := mul_le_mul_of_nonneg_right hbig (sq_nonneg Y)
    _ = Y^3 := by ring
  calc
    (qcost M:ℝ)^2 ≤ (Y^3)^2 := by gcongr
    _ = Y^6 := by ring
    _ = (M:ℝ)^ε := by
      change ((M:ℝ)^δ)^(6:ℕ) = (M:ℝ)^ε
      rw [← Real.rpow_mul_natCast hpos.le]
      congr 1
      norm_num [δ] <;> ring

theorem qcost_sq_le_rpow_from {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, (qcost M:ℝ)^2 ≤ (M:ℝ)^ε :=
  eventually_atTop.mp (eventually_qcost_sq_le_rpow hε)

/-- If the interval has length at least M^(1+ε), the full integer cover budget
    q(M)² M fits for all sufficiently large support sizes M. -/
theorem eventually_cover_budget {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ N : ℕ, (M:ℝ)^(1+ε) ≤ N → qcost M ^ 2 * M ≤ N := by
  filter_upwards [eventually_qcost_sq_le_rpow hε, eventually_ge_atTop (1:ℕ)] with M hcost hM
  intro N hN
  have hp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hreal : (qcost M:ℝ)^2 * M ≤ (N:ℝ) := calc
    (qcost M:ℝ)^2 * M ≤ (M:ℝ)^ε * M := mul_le_mul_of_nonneg_right hcost hp.le
    _ = (M:ℝ)^(1+ε) := by rw [Real.rpow_add hp, Real.rpow_one, mul_comm]
    _ ≤ (N:ℝ) := hN
  exact_mod_cast hreal

/-- A fixed digit alphabet of size b in radix q has enough ambient space for
    the full cover budget at every sufficiently large tensor power. -/
theorem eventually_tensor_budget {b q : ℕ} (hb : 2 ≤ b) (hbq : b < q) :
    ∀ᶠ t : ℕ in atTop, qcost (b^t)^2 * b^t ≤ q^t := by
  have hbR : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hbqR : (b:ℝ) < q := by exact_mod_cast hbq
  have hqR : 0 < (q:ℝ) := by linarith
  let ε := logb (b:ℝ) q - 1
  have hlog : 1 < logb (b:ℝ) q :=
    (Real.lt_logb_iff_rpow_lt hbR hqR).2 (by simpa only [Real.rpow_one] using hbqR)
  have hε : 0 < ε := sub_pos.mpr hlog
  have hbase : (b:ℝ)^(1+ε) = q := by
    rw [show 1+ε = logb (b:ℝ) q by dsimp [ε]; ring]
    exact Real.rpow_logb (by linarith) (by linarith) hqR
  have ht : Tendsto (fun t : ℕ => b^t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega)
  filter_upwards [ht.eventually (eventually_cover_budget hε)] with t hfit
  apply hfit (q^t)
  simp only [Nat.cast_pow, ← Real.rpow_pow_comm (by exact_mod_cast (Nat.zero_le b) : (0:ℝ) ≤ b),
    hbase, le_refl]

end PRNCoverRange


/- A uniform relative-density estimate on every remainder bounds the size of a finite cover. -/

namespace PRNRelativeCover

open Finset
open scoped Classical

/-- Every `k` successive extractions reduce the number of uncovered points by at least half. -/
theorem relative_cover {X : Type*} (S : Finset X) (P : Finset X → Prop) (k : ℕ)
    (hk : 0 < k)
    (hex : ∀ U ⊆ S, U.Nonempty → ∃ T ⊆ U, P T ∧ U.card ≤ k * T.card) :
    ∃ q : ℕ, q ≤ k * (Nat.log 2 S.card + 1) ∧ ∃ B : Fin q → Finset X,
      S ⊆ Finset.univ.biUnion B ∧ ∀ i, B i ⊆ S ∧ P (B i) := by
  classical
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let z : ℝ := (k : ℝ)⁻¹ + 1
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzpow : 2 ≤ z ^ k := calc
    (2 : ℝ) = (k : ℝ)⁻¹ * k + 1 := by rw [inv_mul_cancel₀ hk'.ne']; norm_num
    _ ≤ z ^ k := Real.mul_add_one_le_add_one_pow (inv_nonneg.mpr hk'.le) k
  have decay (m : ℕ) : ∃ (U : Finset X) (C : Finset (Finset X)),
      U ⊆ S ∧ C.card ≤ m ∧ (∀ T ∈ C, T ⊆ S ∧ P T) ∧
      (∀ x ∈ S, x ∈ U ∨ ∃ T ∈ C, x ∈ T) ∧ z ^ m * (U.card : ℝ) ≤ S.card := by
    induction m with
    | zero =>
      exact ⟨S, ∅, Finset.Subset.rfl, by simp, by simp, fun _ h => Or.inl h, by simp⟩
    | succ m ih =>
      obtain ⟨U, C, hUS, hcount, hgood, hcover, hsize⟩ := ih
      rcases U.eq_empty_or_nonempty with rfl | hu
      · exact ⟨∅, C, hUS, hcount.trans (Nat.le_succ _), hgood, hcover, by simp⟩
      obtain ⟨T, hTU, hP, hcard⟩ := hex U hUS hu
      have hsum : ((U \ T).card : ℝ) + T.card = U.card := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hTU
      have hV : (U \ T).card ≤ U.card := Finset.card_le_card Finset.sdiff_subset
      have hprod : (U \ T).card ≤ T.card * k := by
        simpa only [Nat.mul_comm k] using hV.trans hcard
      have hdiv : ((U \ T).card : ℝ) / k ≤ T.card := by
        apply (div_le_iff₀ hk').mpr
        exact_mod_cast hprod
      have hstep : z * ((U \ T).card : ℝ) ≤ U.card := calc
        z * ((U \ T).card : ℝ) = ((U \ T).card : ℝ) / k + (U \ T).card := by
          dsimp [z]; rw [div_eq_mul_inv]; ring
        _ ≤ _ := by linarith only [hsum, hdiv]
      refine ⟨U \ T, insert T C, Finset.sdiff_subset.trans hUS,
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcount), ?_, ?_, ?_⟩
      · intro V hV
        rcases Finset.mem_insert.mp hV with rfl | hV
        · exact ⟨hTU.trans hUS, hP⟩
        · exact hgood V hV
      · intro x hx
        rcases hcover x hx with hU | ⟨V, hV, hxV⟩
        · by_cases hxT : x ∈ T
          · exact Or.inr ⟨T, Finset.mem_insert_self _ _, hxT⟩
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨hU, hxT⟩)
        · exact Or.inr ⟨V, Finset.mem_insert_of_mem hV, hxV⟩
      · calc
          z ^ (m+1) * ((U \ T).card : ℝ) = z ^ m * (z * (U \ T).card) := by
            rw [pow_succ, mul_assoc]
          _ ≤ z ^ m * (U.card : ℝ) := mul_le_mul_of_nonneg_left hstep (pow_nonneg hz _)
          _ ≤ S.card := hsize
  let L := Nat.log 2 S.card + 1
  have hL : (S.card : ℝ) < (2 : ℝ) ^ L := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) S.card
  have hpow : (2 : ℝ) ^ L ≤ z ^ (k * L) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hzpow L
  obtain ⟨U, C, _, hcount, hgood, hcover, hsize⟩ := decay (k * L)
  have hnon : ¬U.Nonempty := by
    intro hu
    have hone : 1 ≤ (U.card : ℝ) := by
      exact_mod_cast (show 1 ≤ U.card from Finset.card_pos.mpr hu)
    have hcontra := calc
      (S.card : ℝ) < z ^ (k * L) := hL.trans_le hpow
      _ ≤ z ^ (k * L) * U.card := le_mul_of_one_le_right (pow_nonneg hz _) hone
      _ ≤ S.card := hsize
    exact (lt_irrefl _ hcontra)
  let e := Fintype.equivFin (↥C)
  refine ⟨Fintype.card (↥C), by simpa [L] using hcount,
    fun i => (e.symm i).val, ?_, fun i => hgood _ (e.symm i).property⟩
  intro x hx
  rcases hcover x hx with hxU | ⟨T, hT, hxT⟩
  · exact (hnon ⟨x, hxU⟩).elim
  · refine Finset.mem_biUnion.mpr ⟨e ⟨T, hT⟩, Finset.mem_univ _, ?_⟩
    simpa using hxT

end PRNRelativeCover


namespace PRNHereditaryCover

open Finset Real PRNExtraction PRNCoverRange

/-- A uniform extraction rate for all subsets of a finite support of at most M elements. -/
theorem extraction_with_cost {M : ℕ} (A : Finset ℕ) (ha : A.Nonempty) (hc : A.card ≤ M) :
    ∃ B ⊆ A, (B : Set ℕ).IsAPOfLengthFree 3 ∧ A.card ≤ kcost M * B.card := by
  obtain ⟨B,hB,hf,hsize⟩ := extraction A ha
  refine ⟨B,hB,hf,?_⟩
  let Q := max (2:ℝ) (((orderedMidpoints A).card:ℝ)/A.card)
  let U := max (2:ℝ) M
  have hA : 0 < (A.card:ℝ) := by exact_mod_cast ha.card_pos
  have hQ : 0 < Q := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left _ _)
  have hT : (orderedMidpoints A).card ≤ A.card*A.card := calc
    _ ≤ (A ×ˢ A).card := card_le_card (filter_subset _ _)
    _ = _ := card_product _ _
  have hQU : Q ≤ U := by
    apply max_le_max_left
    have hr : ((orderedMidpoints A).card : ℝ)/A.card ≤ A.card := (div_le_iff₀ hA).2 (by exact_mod_cast hT)
    exact hr.trans (by exact_mod_cast hc)
  have hd := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hQ hQU
  have hsqrt : sqrt (2*logb 2 Q) ≤ sqrt (2*logb 2 U) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd (by norm_num))
  have hpow : (2:ℝ)^(2*sqrt (2*logb 2 Q)) ≤ (2:ℝ)^(2*sqrt (2*logb 2 U)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hden := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(2*sqrt (2*logb 2 Q)))).mp hsize
  have hround : 131584*(2:ℝ)^(2*sqrt (2*logb 2 U)) ≤ kcost M := Nat.le_ceil _
  have hn : (A.card:ℝ) ≤ 131584*(2:ℝ)^(2*sqrt (2*logb 2 Q))*B.card := by
    linarith only [hden]
  have bound : (A.card:ℝ) ≤ (kcost M:ℝ)*B.card :=
    hn.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hpow (by norm_num)).trans hround) (by positivity))
  exact_mod_cast bound

end PRNHereditaryCover


namespace PRNExtraction

open Finset Real

/-- The constant in the power-form consequence of the Pohoata–Roche-Newton bound. -/
noncomputable def powerConstant (δ : ℝ) : ℝ := 1/(2*131584*(2:ℝ)^(2/δ))

theorem powerConstant_pos (δ : ℝ) : 0 < powerConstant δ := by
  unfold powerConstant
  positivity

private theorem sqrt_exponent {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) :
    2*sqrt (2*L) ≤ δ*L+2/δ := by
  apply le_of_mul_le_mul_left _ hδ
  calc
    δ*(2*sqrt (2*L)) ≤ δ*(δ*L)+2 := by
      have he := Real.sq_sqrt (show 0 ≤ 2*L by positivity)
      nlinarith only [sq_nonneg (δ*sqrt (2*L)-2), congrArg (fun a : ℝ => δ^2*a) he]
    _ = δ*(δ*L+2/δ) := by field_simp [hδ.ne'] <;> ring

/-- Every nonempty finite set of M natural numbers has a three-free subset
of size at least a fixed constant times M raised to the power 1−δ. -/
theorem power_extraction {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (A : Finset ℕ) (hA : A.Nonempty) : ∃ B ⊆ A, (B : Set ℕ).IsAPOfLengthFree 3 ∧
      powerConstant δ * A.card ≤ (A.card : ℝ)^δ * B.card := by
  let M : ℝ := A.card
  let Q : ℝ := max 2 (((orderedMidpoints A).card : ℝ) / M)
  have hM1 : 1 ≤ M := by dsimp [M]; exact_mod_cast (show 1 ≤ A.card from hA.card_pos)
  have hM : 0 < M := by linarith
  have hQ2 : 2 ≤ Q := le_max_left _ _
  have hQ : 0 < Q := by linarith
  have hcard : (orderedMidpoints A).card ≤ A.card*A.card := calc
    _ ≤ (A ×ˢ A).card := card_le_card (filter_subset _ _)
    _ = _ := card_product _ _
  have hratio : ((orderedMidpoints A).card : ℝ) / M ≤ M :=
    (div_le_iff₀ hM).2 (by dsimp [M]; exact_mod_cast hcard)
  have hQle : Q ≤ 2*M := max_le (by linarith) (by linarith)
  have hlog : 0 ≤ logb 2 Q := Real.logb_nonneg (by norm_num) (by linarith)
  have h2 : (2:ℝ)^δ ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hδ1
  have hloss : (2:ℝ)^(2*sqrt (2*logb 2 Q)) ≤ (2*M^δ)*(2:ℝ)^(2/δ) := calc
    _ ≤ (2:ℝ)^(δ*logb 2 Q+2/δ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (sqrt_exponent hlog hδ)
    _ = Q^δ * (2:ℝ)^(2/δ) := by
      rw [Real.rpow_add (by norm_num),mul_comm δ,Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hQ]
    _ ≤ (2*M)^δ * (2:ℝ)^(2/δ) := by
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hQ.le hQle hδ.le) (by positivity)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) hM.le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
  obtain ⟨B,hBA,hfree,hsize⟩ := extraction A hA
  refine ⟨B,hBA,hfree,?_⟩
  change ((1:ℝ)/131584)*M / (2:ℝ)^(2*sqrt (2*logb 2 Q)) ≤ B.card at hsize
  have hb := ((div_le_iff₀ (by positivity)).mp hsize).trans
    (mul_le_mul_of_nonneg_left hloss (Nat.cast_nonneg B.card))
  change powerConstant δ * M ≤ M^δ * B.card
  rw [show powerConstant δ*M=M/(2*131584*(2:ℝ)^(2/δ)) by
    simp [powerConstant,div_eq_mul_inv,mul_comm]]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [hb]

end PRNExtraction


/- Finite midpoint degrees for the incidence criterion arising from
    Pohoata–Roche-Newton, Proposition 6.7, and M3r1al's notes 207197 and 208291.
    A pair of endpoints is ordered and may coincide. -/

namespace PRNLowDegree

open Finset PRNExtraction

/-- Count the ordered pairs of endpoints in S with prescribed midpoint x. -/
def midDegree (S : Finset ℕ) (x : ℕ) : ℕ :=
  ((S ×ˢ S).filter fun e => e.1+e.2 = 2*x).card

theorem orderedMidpoints_card (A : Finset ℕ) :
    (orderedMidpoints A).card = ∑ x ∈ A, midDegree A x := by
  let center (e : ℕ × ℕ) := (e.1+e.2)/2
  have hmap : ∀ e ∈ orderedMidpoints A, center e ∈ A := by
    intro e he
    obtain ⟨y, hy, h⟩ := (mem_filter.mp he).2
    have hc : center e = y := by dsimp [center]; omega
    exact hc.symm ▸ hy
  calc
    (orderedMidpoints A).card = ∑ x ∈ A, ((orderedMidpoints A).filter fun e => center e = x).card :=
      card_eq_sum_card_fiberwise hmap
    _ = ∑ x ∈ A, midDegree A x := by
      apply sum_congr rfl
      intro x hx
      apply congrArg Finset.card
      ext e
      simp only [orderedMidpoints, mem_filter]
      constructor
      · rintro ⟨⟨hab, y, hy, he⟩, hcx⟩
        refine ⟨hab, ?_⟩
        dsimp [center] at hcx
        omega
      · rintro ⟨hab, he⟩
        refine ⟨⟨hab, x, hx, he⟩, ?_⟩
        dsimp [center]
        omega

theorem midDegree_mono {A S : Finset ℕ} (hAS : A ⊆ S) (x : ℕ) :
    midDegree A x ≤ midDegree S x := by
  apply card_le_card
  intro e he
  obtain ⟨hend, heq⟩ := mem_filter.mp he
  obtain ⟨hl, hr⟩ := mem_product.mp hend
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hAS hl, hAS hr⟩, heq⟩

/-- Ambient degree bounds on the selected centers also bound the internal count. -/
theorem count_le_of_midDegree {A S : Finset ℕ} {D : ℕ} (hAS : A ⊆ S)
    (hD : ∀ x ∈ A, midDegree S x ≤ D) : (orderedMidpoints A).card ≤ D*A.card := calc
  (orderedMidpoints A).card = ∑ x ∈ A, midDegree A x := orderedMidpoints_card A
  _ ≤ ∑ _x ∈ A, D := sum_le_sum (fun x hx => (midDegree_mono hAS x).trans (hD x hx))
  _ = D*A.card := by simp [Nat.mul_comm]

/-- At least half the points have midpoint degree at most twice the average bound. -/
theorem half_have_low_degree (S : Finset ℕ) {D : ℕ}
    (hT : (orderedMidpoints S).card ≤ D*S.card) :
    S.card ≤ 2*(S.filter fun x => midDegree S x ≤ 2*D).card := by
  let G := S.filter fun x => midDegree S x ≤ 2*D
  let B := S.filter fun x => ¬ midDegree S x ≤ 2*D
  have hsplit : G.card+B.card = S.card :=
    card_filter_add_card_filter_not (s := S) (fun x => midDegree S x ≤ 2*D)
  have hbad : (2*D+1)*B.card ≤ (orderedMidpoints S).card := calc
    (2*D+1)*B.card = ∑ _x ∈ B, (2*D+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ B, midDegree S x := sum_le_sum (fun x hx => by
      have h : ¬ midDegree S x ≤ 2*D := (mem_filter.mp hx).2
      omega)
    _ ≤ ∑ x ∈ S, midDegree S x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)
    _ = (orderedMidpoints S).card := (orderedMidpoints_card S).symm
  change S.card ≤ 2*G.card
  by_contra! h
  have hpos : 0 < B.card := by omega
  have hcap := Nat.mul_le_mul_left D (show S.card ≤ 2*B.card by omega)
  have hcontra := hbad.trans (hT.trans hcap)
  nlinarith only [hcontra,hpos]

/-- The explicit PRN extraction bound with the midpoint degree in S as input. -/
theorem extract_low_degree {A S : Finset ℕ} {D : ℕ} (ha : A.Nonempty) (hAS : A ⊆ S)
    (hD : ∀ x ∈ A, midDegree S x ≤ D) :
    ∃ B ⊆ A, (B : Set ℕ).IsAPOfLengthFree 3 ∧
      ((1:ℝ)/131584)*A.card/(2:ℝ)^(2*Real.sqrt (2*Real.logb 2 (max 2 (D:ℝ)))) ≤ B.card := by
  let Q := max (2:ℝ) (((orderedMidpoints A).card:ℝ)/A.card)
  have hcard : 0 < (A.card:ℝ) := by exact_mod_cast ha.card_pos
  have hT : ((orderedMidpoints A).card:ℝ) ≤ (D:ℝ)*A.card := by exact_mod_cast count_le_of_midDegree hAS hD
  have hQ : Q ≤ max 2 (D:ℝ) := max_le_max_left _ ((div_le_iff₀ hcard).2 hT)
  have hQpos : 0 < Q := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left _ _)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hQpos hQ
  have hroot := Real.sqrt_le_sqrt (show 2*Real.logb 2 Q ≤ 2*Real.logb 2 (max 2 (D:ℝ)) by linarith)
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (show 2*Real.sqrt (2*Real.logb 2 Q) ≤ 2*Real.sqrt (2*Real.logb 2 (max 2 (D:ℝ))) by linarith)
  obtain ⟨B, hB, hf, he⟩ := extraction A ha
  refine ⟨B, hB, hf, ?_⟩
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow).trans he

end PRNLowDegree


/- The finite qcost bounds determine its leading stretched-exponential factor.
    This is a statement about the cost of the specified repeated-extraction
    cover. It does not assert a lower bound for the optimal number of colors. -/

namespace PRNStretchedRange

open Real Filter PRNCoverRange

/-- The polynomial prefactor is explicit, and the exponential factor on both
    sides is identical. -/
theorem qcost_sandwich {M : ℕ} (hM : 2 ≤ M) :
    (2:ℝ)^(4*sqrt (2*logb 2 M)) ≤ (qcost M:ℝ)^2 ∧
    (qcost M:ℝ)^2 ≤ (526340*(logb 2 M+2))^2*(2:ℝ)^(4*sqrt (2*logb 2 M)) := by
  let L := logb 2 (M:ℝ)
  let X := (2:ℝ)^(2*sqrt (2*L))
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hX : 1 ≤ X := Real.one_le_rpow (by norm_num) (by positivity)
  have hX0 : 0 ≤ X := by linarith
  have hk₁ : 131584*X ≤ (kcost M:ℝ) := by
    unfold kcost
    rw [max_eq_right hm]
    exact Nat.le_ceil _
  have hk₂ : (kcost M:ℝ) ≤ 131585*X := calc
    (kcost M:ℝ) ≤ 131584*X+1 := by
      unfold kcost
      rw [max_eq_right hm]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ 131585*X := by linarith
  have hlog : (Nat.log 2 M:ℝ) ≤ L := by simpa [L] using Real.natLog_le_logb M 2
  have hq : (qcost M:ℝ) = 4*(kcost M:ℝ)*((Nat.log 2 M:ℝ)+2) := by simp [qcost]
  have hq₁ : X ≤ (qcost M:ℝ) := calc
    X ≤ 4*(kcost M:ℝ) := by linarith
    _ ≤ 4*(kcost M:ℝ)*((Nat.log 2 M:ℝ)+2) := le_mul_of_one_le_right (by positivity)
      (by
        have hnon : 0 ≤ (Nat.log 2 M:ℝ) := by positivity
        linarith)
    _ = (qcost M:ℝ) := hq.symm
  have hq₂ : (qcost M:ℝ) ≤ (526340*(L+2))*X := calc
    (qcost M:ℝ) = 4*(kcost M:ℝ)*((Nat.log 2 M:ℝ)+2) := hq
    _ ≤ 4*(131585*X)*(L+2) := mul_le_mul (mul_le_mul_of_nonneg_left hk₂ (by norm_num))
      (by linarith only [hlog]) (by positivity) (by positivity)
    _ = (526340*(L+2))*X := by ring
  have hX₂ : X^(2:ℕ) = (2:ℝ)^(4*sqrt (2*L)) := by
    change ((2:ℝ)^(2*sqrt (2*L)))^(2:ℕ) = _
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    congr 1 <;> push_cast <;> ring
  change (2:ℝ)^(4*sqrt (2*L)) ≤ (qcost M:ℝ)^2 ∧ _
  constructor
  · rw [← hX₂]
    gcongr
  · calc
      (qcost M:ℝ)^2 ≤ ((526340*(L+2))*X)^2 := by gcongr
      _ = (526340*(L+2))^2*(2:ℝ)^(4*sqrt (2*L)) := by rw [mul_pow, hX₂]

private theorem absorb_polynomial (η : ℝ) (hη : 0 < η) :
    ∀ᶠ y : ℝ in atTop, (3*526340:ℝ)^2*y^4 ≤ (2:ℝ)^(η*y) := by
  let C : ℝ := (3*526340)^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hlog : 0 < log (2:ℝ) := log_pos (by norm_num)
  have h := (isLittleO_pow_exp_pos_mul_atTop 4 (mul_pos hlog hη)).bound (one_div_pos.mpr hC)
  filter_upwards [h] with y hy
  have hy' : y^4 ≤ (1/C)*exp ((log 2*η)*y) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ y^4 by positivity),
      abs_of_pos (exp_pos _)] using hy
  have hdiv : y^4 ≤ exp ((log 2*η)*y) / C := by simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hy'
  have hprod := (le_div_iff₀ hC).mp hdiv
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), ← mul_assoc (log 2) η y]
  change C*y^4 ≤ _
  exact (mul_comm C (y^4)).le.trans hprod

/-- For every positive margin the leading coefficient in log₂(qcost²) is at
    most 4√2 plus that margin. The finite lower bound above has coefficient 4√2. -/
theorem eventually_stretched {η : ℝ} (hη : 0 < η) : ∀ᶠ M : ℕ in atTop,
    (qcost M:ℝ)^2 ≤ (2:ℝ)^((4*sqrt 2+η)*sqrt (logb 2 M)) := by
  have htL : Tendsto (fun M : ℕ => logb 2 (M:ℝ)) atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  have ht := Real.tendsto_sqrt_atTop.comp htL
  filter_upwards [eventually_ge_atTop (2:ℕ), htL.eventually_ge_atTop 1,
    ht.eventually (absorb_polynomial η hη)] with M hM hL hsmall
  let L := logb 2 (M:ℝ)
  have hL₁ : 1 ≤ L := hL
  have hsq : sqrt L ^2 = L := sq_sqrt (by linarith)
  have fourth : sqrt L ^4 = L^2 := by rw [show sqrt L ^4 = (sqrt L ^2)^2 by ring, hsq]
  have hpoly : (526340*(L+2))^2 ≤ (2:ℝ)^(η*sqrt L) := calc
    (526340*(L+2))^2 ≤ ((3*526340)*L)^2 := by
      exact pow_le_pow_left₀ (by linarith only [hL₁]) (by linarith only [hL₁]) 2
    _ = (3*526340:ℝ)^2 * sqrt L^4 := by rw [fourth]; ring
    _ ≤ (2:ℝ)^(η*sqrt L) := hsmall
  calc
    (qcost M:ℝ)^2 ≤ (526340*(L+2))^2*(2:ℝ)^(4*sqrt (2*L)) := (qcost_sandwich hM).2
    _ ≤ (2:ℝ)^(η*sqrt L)*(2:ℝ)^(4*sqrt (2*L)) := mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = (2:ℝ)^((4*sqrt 2+η)*sqrt L) := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
      congr 1 <;> ring

theorem eventually_stretched_budget {η : ℝ} (hη : 0 < η) : ∀ᶠ M : ℕ in atTop,
    ∀ N : ℕ, (M:ℝ)*(2:ℝ)^((4*sqrt 2+η)*sqrt (logb 2 M)) ≤ N → qcost M^2*M ≤ N := by
  filter_upwards [eventually_stretched hη] with M hcost
  intro N hN
  have h : (qcost M:ℝ)^2*M ≤ (N:ℝ) := (mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg M)).trans
    (by simpa only [mul_comm (M:ℝ)] using hN)
  exact_mod_cast h

end PRNStretchedRange

namespace PRNCover
open Finset Filter PRNCoverRange

/-- Every finite set of natural numbers is covered by an explicit subpower number of
three-term-progression-free subsets. -/
theorem universal_cover (S : Finset ℕ) :
    ∃ q : ℕ, q ≤ qcost S.card ∧ ∃ B : Fin q → Finset ℕ,
      S ⊆ univ.biUnion B ∧ ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  have hk : 0 < kcost S.card := by
    unfold kcost
    apply Nat.ceil_pos.mpr
    positivity
  obtain ⟨q,hq,B,hcover,hgood⟩ := PRNRelativeCover.relative_cover S
    (fun A => (A:Set ℕ).IsAPOfLengthFree 3) (kcost S.card) hk
    (fun U hU hne => PRNHereditaryCover.extraction_with_cost U hne (card_le_card hU))
  refine ⟨q,hq.trans ?_,B,?_,hgood⟩
  · unfold qcost
    exact Nat.mul_le_mul (by omega) (by omega)
  · have heq : (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat :=
      Subsingleton.elim _ _
    rw [heq] at hcover
    exact hcover

/-- In the dense range N < |S|², any fixed polynomial gap between |S| and the ambient
interval length N suffices for the requested cover, with budget q² |S| ≤ N. -/
theorem polynomial_gap_cover {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc 1 N → N < S.card^2 →
      (S.card:ℝ)^(1+ε) ≤ N → ∃ q : ℕ, ∃ B : Fin q → Finset ℕ, S ⊆ univ.biUnion B ∧
        (∀ i, B i ⊆ Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
        q^2*S.card ≤ N := by
  obtain ⟨M₀,hlarge⟩ := eventually_atTop.mp (eventually_cover_budget hε)
  filter_upwards [eventually_ge_atTop (M₀^2)] with N hN
  intro S hS hdense hgap
  have hm : M₀ ≤ S.card := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h.le 2
    omega
  obtain ⟨q,hq,B,hcover,hgood⟩ := universal_cover S
  exact ⟨q,B,hcover,fun i => ⟨(hgood i).1.trans hS,(hgood i).2⟩,
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 2)).trans (hlarge S.card hm N hgap)⟩

/-- No fixed radix q and digit count b < q produces a counterexample at arbitrarily
large powers, even if the support of size b^t is chosen freely at each t. -/
theorem tensor_cover {b q : ℕ} (hb : 2 ≤ b) (hbq : b < q) :
    ∀ᶠ t : ℕ in atTop, ∀ S : Finset ℕ, S.card = b^t → S ⊆ Icc 1 (q^t) →
      ∃ c : ℕ, ∃ B : Fin c → Finset ℕ, S ⊆ univ.biUnion B ∧
        (∀ i, B i ⊆ Icc 1 (q^t) ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
        c^2*S.card ≤ q^t := by
  filter_upwards [eventually_tensor_budget hb hbq] with t hbound
  intro S hcard hS
  obtain ⟨c,hc,B,hcover,hgood⟩ := universal_cover S
  refine ⟨c,B,hcover,fun i => ⟨(hgood i).1.trans hS,(hgood i).2⟩,?_⟩
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc 2)).trans (by simpa [hcard] using hbound)

/-- A stretched-exponential ambient gap suffices even for arbitrary supports.
The leading coefficient is stated using logarithms to base two. -/
theorem stretched_gap_cover {η : ℝ} (hη : 0 < η) :
    ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, S.card = M → ∀ N : ℕ, S ⊆ Icc 1 N →
      (M:ℝ)*(2:ℝ)^((4*Real.sqrt 2+η)*Real.sqrt (Real.logb 2 M)) ≤ N →
      ∃ q : ℕ, ∃ B : Fin q → Finset ℕ, S ⊆ univ.biUnion B ∧
        (∀ i, B i ⊆ Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
        q^2*M ≤ N := by
  filter_upwards [PRNStretchedRange.eventually_stretched_budget hη] with M hfit
  intro S hcard N hSN hgap
  obtain ⟨q,hq,B,hcover,hgood⟩ := universal_cover S
  rw [hcard] at hq
  exact ⟨q,B,hcover,fun i => ⟨(hgood i).1.trans hSN,(hgood i).2⟩,
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 2)).trans (hfit N hgap)⟩

end PRNCover

#print axioms PRNCoverRange.eventually_qcost_sq_le_rpow
#print axioms PRNCoverRange.eventually_cover_budget
#print axioms PRNCoverRange.eventually_tensor_budget
#print axioms PRNRelativeCover.relative_cover
#print axioms PRNHereditaryCover.extraction_with_cost
#print axioms PRNExtraction.power_extraction
#print axioms PRNLowDegree.orderedMidpoints_card
#print axioms PRNLowDegree.half_have_low_degree
#print axioms PRNLowDegree.extract_low_degree
#print axioms PRNCover.universal_cover
#print axioms PRNCover.polynomial_gap_cover
#print axioms PRNCover.tensor_cover
#print axioms PRNStretchedRange.qcost_sandwich
#print axioms PRNStretchedRange.eventually_stretched_budget
#print axioms PRNCover.stretched_gap_cover
