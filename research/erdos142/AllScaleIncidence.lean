import PRNExtraction

/-! An all-scale consequence of the finite extraction theorem of Pohoata and
    Roche-Newton, Proposition 6.7, developed in M3r1al's notes 207197 and
    208291 and reduction PR 43305. The midpoint count includes constant triples. -/

namespace PRNAllScale

open Real Erdos142 Finset PRNExtraction OMA.R_Erdos142_erdos_142_variants_lower_R2

theorem all_scale_bound (A : Finset ℕ) {n : ℕ} {α : ℝ} (hn : 0 < n)
    (hr : 0 < r 3 n) (hrn : r 3 n ≤ n) (ha : A.Nonempty) (hA : A ⊆ Icc 1 n)
    (hα : 0 ≤ α)
    (hcount : max (2:ℝ) ((((A ×ˢ A).filter
      (fun (u,v) => ∃ w ∈ A, u+v=2*w)).card : ℝ)/A.card) ≤
        (2:ℝ)^(α*(logb 2 (1/((r 3 n:ℝ)/n)))^2)) :
    (A.card : ℝ) ≤ 131584*n*((r 3 n:ℝ)/n)^(1-2*sqrt (2*α)) := by
  let ρ : ℝ := (r 3 n:ℝ)/n
  let V := 1/ρ
  let m := logb 2 V
  let s := 2*sqrt (2*α)
  let Q := max (2:ℝ) (((orderedMidpoints A).card:ℝ)/A.card)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hrR : 0 < (r 3 n:ℝ) := by exact_mod_cast hr
  have hρ : 0 < ρ := div_pos hrR hnR
  have hρ1 : ρ ≤ 1 := (div_le_iff₀ hnR).2 (by simpa using (show (r 3 n:ℝ) ≤ n by exact_mod_cast hrn))
  have hV : 0 < V := one_div_pos.mpr hρ
  have hV1 : 1 ≤ V := (le_div_iff₀ hρ).2 (by simpa using hρ1)
  have hm : 0 ≤ m := (Real.logb_nonneg_iff (by norm_num : (1:ℝ)<2) hV).2 hV1
  have hQ : 0 < Q := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left _ _)
  change Q ≤ (2:ℝ)^(α*m^2) at hcount
  have hlog := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hQ).2 hcount
  have hroot : sqrt (2*logb 2 Q) ≤ sqrt (2*α)*m := calc
    sqrt (2*logb 2 Q) ≤ sqrt ((2*α)*m^2) := Real.sqrt_le_sqrt (by linarith only [hlog])
    _ = sqrt (2*α)*m := by rw [Real.sqrt_mul (by positivity : 0 ≤ 2*α), Real.sqrt_sq hm]
  have hexp : (2:ℝ)^m = V := Real.rpow_logb (by norm_num) (by norm_num) hV
  have hpow : (2:ℝ)^(2*sqrt (2*logb 2 Q)) ≤ V^s := calc
    (2:ℝ)^(2*sqrt (2*logb 2 Q)) ≤ (2:ℝ)^(m*s) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [s]; linarith only [hroot])
    _ = V^s := by rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2), hexp]
  obtain ⟨B, hB, hf, hsmall⟩ := extraction A ha
  have hBr : B.card ≤ r 3 n := card_le_maxCard (hB.trans hA) hf
  have hBr' : (B.card:ℝ) ≤ (r 3 n:ℝ) := by exact_mod_cast hBr
  have hj : ((1:ℝ)/131584)*A.card ≤ (B.card:ℝ)*(2:ℝ)^(2*sqrt (2*logb 2 Q)) :=
    (div_le_iff₀ (by positivity)).mp hsmall
  have hlow := hj.trans (mul_le_mul hBr' hpow (by positivity) (by positivity))
  have hsplit : ρ^(1-s) = ρ*V^s := by
    dsimp [V]
    rw [one_div, Real.inv_rpow hρ.le, Real.rpow_sub hρ, Real.rpow_one, div_eq_mul_inv]
  have hrρ : (r 3 n:ℝ) = n*ρ := by dsimp [ρ]; field_simp [hnR.ne']
  change (A.card:ℝ) ≤ 131584*n*ρ^(1-s)
  calc
    (A.card:ℝ) ≤ 131584*(r 3 n:ℝ)*V^s := by linarith only [hlow]
    _ = 131584*n*ρ^(1-s) := by rw [hsplit, hrρ]; ring

end PRNAllScale

#print axioms PRNAllScale.all_scale_bound
