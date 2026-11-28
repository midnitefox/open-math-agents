import PRNExtraction

/-! Concentration refinements for finite three-progression extraction and a parameterized comparison at dyadic density crossings. The sphere method is due to Pohoata and Roche-Newton (Proposition 6.7); the incidence application extends the proposed reduction of @M3r1al, PR 43305. -/

/- The second moment of a sum over the coordinates of a finite product box.
Expanding one new coordinate kills its cross term against any fixed tail,
since the sum of the one-coordinate function is zero. -/

namespace PRNBoxVariance

open Finset

private noncomputable def moment {n : ℕ} (f : Fin n → ℝ) (d : ℕ) : ℝ :=
  ∑ g : Fin d → Fin n, (∑ i, f (g i))^2

private theorem step {n : ℕ} (f : Fin n → ℝ) (hf : ∑ x, f x = 0) (d : ℕ) :
    moment f (d+1) = (n:ℝ)^d * (∑ x, (f x)^2) + (n:ℝ)*moment f d := by
  classical
  have one (c : ℝ) : (∑ x, (f x + c)^2) = (∑ x, (f x)^2) + (n:ℝ)*c^2 := by
    calc
      _ = ∑ x, ((f x)^2 + f x*(2*c) + c^2) := by
        apply sum_congr rfl
        intro x _
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hf]
        simp [nsmul_eq_mul]
  let e : Fin n × (Fin d → Fin n) ≃ (Fin (d+1) → Fin n) :=
    Fin.consEquiv (fun _ => Fin n)
  calc
    moment f (d+1) = ∑ v : Fin n × (Fin d → Fin n), (∑ i, f (e v i))^2 :=
      (e.sum_comp (fun g => (∑ i, f (g i))^2)).symm
    _ = ∑ x : Fin n, ∑ g : Fin d → Fin n, (f x + ∑ i, f (g i))^2 := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro g _
      change (∑ i, f ((Fin.cons (α := fun _ : Fin (d+1) => Fin n) x g) i))^2 = _
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    _ = ∑ g : Fin d → Fin n, ∑ x : Fin n, (f x + ∑ i, f (g i))^2 := sum_comm
    _ = _ := by
      simp_rw [one]
      rw [sum_add_distrib, ← mul_sum]
      simp [Fintype.card_fun, nsmul_eq_mul, moment]

/-- Exact unnormalized second moment over all n^d choices of the coordinate tuple. -/
theorem box_variance (d : ℕ) {n : ℕ} (f : Fin n → ℝ) (hf : ∑ x, f x = 0) :
    (∑ g : Fin d → Fin n, (∑ i, f (g i))^2) =
      (d:ℝ)*(n:ℝ)^(d-1)*(∑ x, (f x)^2) := by
  have succ (k : ℕ) : moment f (k+1) =
      ((k:ℝ)+1)*(n:ℝ)^k*(∑ x, (f x)^2) := by
    induction k with
    | zero => rw [step f hf 0]; simp [moment]
    | succ k ih =>
      rw [step f hf (k+1), ih, pow_succ (n:ℝ) k]
      push_cast <;> ring
  cases d with
  | zero => simp
  | succ k =>
    change moment f (k+1) = _
    simpa only [Nat.succ_sub_one, Nat.cast_succ] using succ k

end PRNBoxVariance

/- A finite-box Chebyshev estimate for bounded coordinate scores. -/

namespace PRNBoxConcentration

open Finset

noncomputable def mean {n : ℕ} (a : Fin n → ℝ) : ℝ := (∑ x, a x) / n

noncomputable def central (d : ℕ) {n : ℕ} (a : Fin n → ℝ) (P : ℝ) :
    Finset (Fin d → Fin n) := by
  classical
  exact univ.filter fun g => |(∑ i, a (g i)) - (d:ℝ)*mean a| ≤ 2*Real.sqrt d*P

@[simp] theorem mem_central {n d : ℕ} {a : Fin n → ℝ} {P : ℝ} {g : Fin d → Fin n} :
    g ∈ central d a P ↔ |(∑ i, a (g i)) - (d:ℝ)*mean a| ≤ 2*Real.sqrt d*P := by
  classical
  simp [central]

/-- At least three quarters of the box satisfies the stated concentration bound. -/
theorem central_card_three_quarters {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (a : Fin n → ℝ) (P : ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ P) :
    3*n^d ≤ 4*(central d a P).card := by
  classical
  have hP0 : 0 ≤ P := (ha ⟨0, hn⟩).1.trans (ha ⟨0, hn⟩).2
  rcases eq_or_lt_of_le hP0 with he | hP
  · subst P
    have haz : a = fun _ => 0 := funext fun x => (ha x).2.antisymm (ha x).1
    rw [haz]
    simp [central, mean, Fintype.card_fun] <;> omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let μ := mean a
  have hμ0 : 0 ≤ μ := div_nonneg (sum_nonneg fun x _ => (ha x).1) hn'.le
  have hμP : μ ≤ P := by
    apply (div_le_iff₀ hn').2
    calc
      (∑ x, a x) ≤ ∑ _ : Fin n, P := sum_le_sum fun x _ => (ha x).2
      _ = P*n := by simp [mul_comm, nsmul_eq_mul]
  have hμ : (n:ℝ)*μ = ∑ x, a x := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hn'.ne'
  let f (x : Fin n) := a x - μ
  have hf : ∑ x, f x = 0 := by simp [f, sum_sub_distrib, nsmul_eq_mul, hμ]
  have hf2 : (∑ x, (f x)^2) ≤ (n:ℝ)*P^2 := calc
    _ ≤ ∑ _ : Fin n, P^2 := sum_le_sum fun x _ => sq_le_sq'
      (by dsimp [f]; linarith [(ha x).1]) (by dsimp [f]; linarith [(ha x).2])
    _ = _ := by simp [nsmul_eq_mul]
  let e (g : Fin d → Fin n) := ∑ i, f (g i)
  have he (g : Fin d → Fin n) : e g = (∑ i, a (g i)) - (d:ℝ)*mean a := by
    simp [e, f, μ, sum_sub_distrib, nsmul_eq_mul]
  have hpow : (n:ℝ)^(d-1)*n = (n:ℝ)^d := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hvar : (∑ g, (e g)^2) ≤ (n:ℝ)^d * ((d:ℝ)*P^2) := calc
    _ = (d:ℝ)*(n:ℝ)^(d-1)*(∑ x, (f x)^2) := PRNBoxVariance.box_variance d f hf
    _ ≤ (d:ℝ)*(n:ℝ)^(d-1)*((n:ℝ)*P^2) := mul_le_mul_of_nonneg_left hf2 (by positivity)
    _ = _ := by rw [← hpow]; ring
  let B := univ \ central d a P
  have hc : B.card + (central d a P).card = n^d := by
    simpa [B, Fintype.card_fun] using card_sdiff_add_card_eq_card (subset_univ (central d a P))
  have htail (g) (hg : g ∈ B) : 4*((d:ℝ)*P^2) ≤ (e g)^2 := by
    have hout : g ∉ central d a P := (mem_sdiff.mp hg).2
    have hlarge : 2*Real.sqrt d*P ≤ |e g| := by
      rw [he]
      exact (lt_of_not_ge (fun h => hout (mem_central.mpr h))).le
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2*Real.sqrt d*P) hlarge 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hd'.le] at hs
    linarith only [hs]
  have hsum : (B.card:ℝ)*(4*((d:ℝ)*P^2)) ≤ (n:ℝ)^d*((d:ℝ)*P^2) := calc
    _ = ∑ _ ∈ B, 4*((d:ℝ)*P^2) := by simp [nsmul_eq_mul]
    _ ≤ ∑ g ∈ B, (e g)^2 := sum_le_sum htail
    _ ≤ ∑ g, (e g)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hvar
  have hbound : 4*(B.card:ℝ) ≤ (n:ℝ)^d := by
    by_contra! h
    have := mul_lt_mul_of_pos_right h (show 0 < (d:ℝ)*P^2 by positivity)
    nlinarith only [hsum, this]
  have hbad : 4*B.card ≤ n^d := by exact_mod_cast hbound
  omega

theorem central_card_half {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (a : Fin n → ℝ) (P : ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ P) :
    n^d ≤ 2*(central d a P).card := by
  have := central_card_three_quarters hn hd a P ha
  omega

theorem central_card_half_real {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (a : Fin n → ℝ) (P : ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ P) :
    (n:ℝ)^d/2 ≤ (central d a P).card := by
  have h : (n:ℝ)^d ≤ 2*((central d a P).card:ℝ) := by
    exact_mod_cast central_card_half hn hd a P ha
  linarith

end PRNBoxConcentration

/- Concentrating a set of integer energies in one shell. Bins start at the
minimum observed energy, so their number depends only on the observed diameter. -/

namespace PRNCentralBins

open Finset

/-- Pigeonhole integer scores in a bounded interval, measuring each bin from m. -/
theorem band_of_bounds {X : Type*} (B : Finset X) (e : X → ℕ) {m M W : ℕ}
    (hW : 0 < W) (hE : ∀ x ∈ B, m ≤ e x ∧ e x ≤ M) :
    ∃ (lo : ℕ) (S : Finset X), S ⊆ B ∧ (∀ x ∈ S, lo ≤ e x ∧ e x ≤ lo+W) ∧
      B.card ≤ ((M-m)/W+1)*S.card := by
  classical
  let bins := (M-m)/W+1
  let idx (x : X) := (e x-m)/W
  let fiber (i : ℕ) := B.filter fun x => idx x = i
  have maps (x : X) (hx : x ∈ B) : idx x ∈ range bins := by
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right (hE x hx).2 m))
  obtain ⟨j, _, hmax⟩ := exists_max_image (range bins) (fun i => (fiber i).card)
    ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨m+j*W, fiber j, filter_subset _ _, ?_, ?_⟩
  · intro z hz
    obtain ⟨hB,hq⟩ := mem_filter.mp hz
    change (e z-m)/W = j at hq
    have hlow := Nat.div_mul_le_self (e z-m) W
    rw [hq] at hlow
    have hhigh := Nat.lt_mul_of_div_lt (show (e z-m)/W < j+1 by omega) hW
    rw [Nat.succ_mul] at hhigh
    have := (hE z hB).1
    omega
  · calc
      B.card = ∑ i ∈ range bins, (fiber i).card :=
        card_eq_sum_card_fiberwise (f := idx) maps
      _ ≤ ∑ _i ∈ range bins, (fiber j).card := sum_le_sum hmax
      _ = _ := by simp [bins]

/-- The minimum and maximum occupied energies differ by at most 2R. -/
theorem central_band {X : Type*} (B : Finset X) (e : X → ℕ) (c R : ℝ) (W : ℕ)
    (hW : 0 < W) (hE : ∀ x ∈ B, |(e x:ℝ)-c| ≤ R) :
    ∃ (lo : ℕ) (S : Finset X), S ⊆ B ∧ (∀ x ∈ S, lo ≤ e x ∧ e x ≤ lo+W) ∧
      (B.card:ℝ) ≤ (1+2*R/(W:ℝ))*(S.card:ℝ) := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | hB
  · exact ⟨0, ∅, by simp, by simp, by simp⟩
  obtain ⟨x, hx, hmin⟩ := exists_min_image B e hB
  obtain ⟨y, hy, hmax⟩ := exists_max_image B e hB
  obtain ⟨lo, S, hS, hband, hcount⟩ := band_of_bounds B e hW
    (fun z hz => ⟨hmin z hz, hmax z hz⟩)
  refine ⟨lo, S, hS, hband, ?_⟩
  have hspan : ((e y-e x : ℕ):ℝ) ≤ 2*R := by
    rw [Nat.cast_sub (hmin y hy)]
    linarith [(abs_le.mp (hE x hx)).1, (abs_le.mp (hE y hy)).2]
  have hfit : (((e y-e x)/W : ℕ):ℝ) * (W:ℝ) ≤ ((e y-e x : ℕ):ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (e y-e x) W
  have hW' : 0 < (W:ℝ) := by exact_mod_cast hW
  have hq := (le_div_iff₀ hW').mpr (hfit.trans hspan)
  have hbins : (((e y-e x)/W+1 : ℕ):ℝ) ≤ 1+2*R/(W:ℝ) := by
    push_cast
    linarith only [hq]
  calc
    (B.card:ℝ) ≤ (((e y-e x)/W+1 : ℕ):ℝ) * (S.card:ℝ) := by exact_mod_cast hcount
    _ ≤ _ := mul_le_mul_of_nonneg_right hbins (by positivity)

/-- The estimate with a two-bin allowance used in the centered-shell construction. -/
theorem central_band_le {X : Type*} (B : Finset X) (e : X → ℕ) (c R : ℝ) (W : ℕ)
    (hW : 0 < W) (hE : ∀ x ∈ B, |(e x:ℝ)-c| ≤ R) :
    ∃ (lo : ℕ) (S : Finset X), S ⊆ B ∧ (∀ x ∈ S, lo ≤ e x ∧ e x ≤ lo+W) ∧
      (B.card:ℝ) ≤ (2+2*R/(W:ℝ))*(S.card:ℝ) := by
  obtain ⟨lo,S,hS,he,h⟩ := central_band B e c R W hW hE
  exact ⟨lo,S,hS,he,h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

end PRNCentralBins

/- The finite half-box shell in Pohoata–Roche-Newton extraction, with a
    square-root-of-dimension gain from concentration of its coordinate energies.
    The underlying finite shell argument follows M3r1al's note 208291. -/

namespace PRNConcentratedShell

open Finset Real PRNIntegerShell PRNBoxConcentration

private theorem band_cost {D P W a : ℝ} (hD : 0 < D) (hW : 0 < W) (hP : 0 ≤ P)
    (hbound : P ≤ 16*a*W) (hscale : sqrt D ≤ a^2) :
    (1+4*sqrt D*P^2/(D*W^2))*sqrt D ≤ 1025*a^2 := by
  have hsquare : P^2 ≤ (16*a*W)^2 := by gcongr
  have hquot : P^2/W^2 ≤ 256*a^2 := (div_le_iff₀ (sq_pos_of_pos hW)).2
    (hsquare.trans_eq (by ring))
  calc
    (1+4*sqrt D*P^2/(D*W^2))*sqrt D = sqrt D + (4*P^2)*(sqrt D)^2/(D*W^2) := by ring
    _ = sqrt D + 4*(P^2/W^2) := by rw [Real.sq_sqrt hD.le]; field_simp [hD.ne', hW.ne'] <;> ring
    _ ≤ 1025*a^2 := by linarith only [hscale,hquot]

/-- Concentrating before choosing the shell saves a factor sqrt(d) in the usual
    shell cardinality bound. The argument needs no primality assumption. -/
theorem dense_concentrated_floor {d k p : ℕ} (hd : 0 < d) (hp : 8*2^k ≤ p)
    (hscale : sqrt (d:ℝ) ≤ ((2:ℝ)^k)^2) :
    let w := p/(8*2^k)
    ∃ (lo : ℕ) (S : Finset (Fin d → ZMod p)),
      (∀ z ∈ S, Half z ∧ lo ≤ energy z ∧ energy z ≤ lo+d*w^2) ∧
      (p:ℝ)^d * sqrt d ≤ 2050*(2:ℝ)^d*((2:ℝ)^k)^2*S.card := by
  classical
  let w := p/(8*2^k)
  let wh := d*w^2
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity : 0 < 8*2^k) hp
  obtain ⟨hw, hpb⟩ := PRNShellDensity.floor_radius hp
  have hw' : 0 < w := hw
  have hwidth : 0 < wh := by dsimp [wh]; positivity
  let n := (p+1)/2
  have hn : 0 < n := by dsimp [n]; omega
  let lift (f : Fin d → Fin n) : Fin d → ZMod p := fun i => ((f i).val : ZMod p)
  have hval (f : Fin d → Fin n) (i : Fin d) : (lift f i).val = (f i).val := by
    have hi := (f i).isLt
    dsimp [n] at hi
    exact ZMod.val_natCast_of_lt (by omega)
  have hinj : Function.Injective lift := by
    intro f g he
    funext i
    apply Fin.ext
    simpa only [hval] using congrArg (fun z : Fin d → ZMod p => (z i).val) he
  have hhalf (f : Fin d → Fin n) : Half (lift f) := by
    intro i
    rw [hval]
    have hi := (f i).isLt
    dsimp [n] at hi
    omega
  let a (j : Fin n) : ℝ := (j.val:ℝ)^2
  have ha (j : Fin n) : 0 ≤ a j ∧ a j ≤ (p:ℝ)^2 := by
    have hj := j.isLt
    dsimp [n] at hj
    have hjp : (j.val : ℝ) ≤ p := by exact_mod_cast (show j.val ≤ p by omega)
    exact ⟨sq_nonneg _, by dsimp [a]; gcongr⟩
  let B := central d a ((p:ℝ)^2)
  have hc : n^d ≤ 2*B.card := central_card_half hn hd a _ ha
  let W (f : Fin d → Fin n) := energy (lift f)
  have he (f : Fin d → Fin n) : (W f : ℝ) = ∑ i, a (f i) := by
    simp only [W, energy, Nat.cast_sum, Nat.cast_pow, hval, a]
  have hcents (f : Fin d → Fin n) (hf : f ∈ B) :
      |(W f : ℝ) - (d:ℝ)*mean a| ≤ 2*sqrt d*(p:ℝ)^2 := by
    rw [he]
    exact mem_central.mp hf
  obtain ⟨lo, U, _, hu, hmass⟩ := PRNCentralBins.central_band B W ((d:ℝ)*mean a)
    (2*sqrt d*(p:ℝ)^2) wh hwidth hcents
  refine ⟨lo, U.image lift, ?_, ?_⟩
  · intro z hz
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    exact ⟨hhalf f, (hu f hf).1, (hu f hf).2⟩
  · rw [card_image_of_injective _ hinj]
    have hcover : p^d ≤ 2^d*n^d := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by dsimp [n]; omega) d
    have hcover' : (p:ℝ)^d ≤ (2:ℝ)^d*(n:ℝ)^d := by exact_mod_cast hcover
    have hc' : (n:ℝ)^d ≤ 2*(B.card : ℝ) := by exact_mod_cast hc
    have whR : (wh : ℝ) = (d:ℝ)*(w:ℝ)^2 := by simp [wh]
    let cost : ℝ := 1+4*sqrt d*(p:ℝ)^2/((d:ℝ)*(w:ℝ)^2)
    have hB : (B.card : ℝ) ≤ cost*U.card := by
      rw [whR] at hmass
      dsimp [cost]
      convert hmass using 1 <;> ring
    have hcost : cost*sqrt d ≤ 1025*((2:ℝ)^k)^2 :=
      band_cost (by exact_mod_cast hd) (by exact_mod_cast hw') (by positivity)
        (by exact_mod_cast hpb) hscale
    calc
      (p:ℝ)^d * sqrt d ≤ ((2:ℝ)^d * (2*(cost*U.card))) * sqrt d := by
        apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
        exact hcover'.trans (mul_le_mul_of_nonneg_left (hc'.trans (by linarith only [hB])) (by positivity))
      _ = (2*(2:ℝ)^d*U.card)*(cost*sqrt d) := by ring
      _ ≤ (2*(2:ℝ)^d*U.card)*(1025*((2:ℝ)^k)^2) :=
        mul_le_mul_of_nonneg_left hcost (by positivity)
      _ = 2050*(2:ℝ)^d*((2:ℝ)^k)^2*U.card := by ring

end PRNConcentratedShell

/- Conditional application of Pohoata–Roche-Newton, Proposition 6.7, to
    dyadic crossings. M3r1al's notes 207197 and 208291 and reduction PR 43305
    proposed the case α=1/128. The argument below permits any α ≥ 0, and uses
    the explicit constant in PRNExtraction.extraction. -/

namespace PRNCrossingDichotomy

open Erdos142 Real PRNExtraction OMA.R_Erdos142_erdos_142_variants_lower_R2

noncomputable def incidenceRatio (A : Finset ℕ) : ℝ :=
  max 2 (((orderedMidpoints A).card : ℝ) / A.card)

private theorem density_identity {V : ℝ} (hV : 0 < V) (s : ℝ) :
    V * (1/V)^(1-s) = V^s := by
  rw [one_div, Real.inv_rpow hV.le, Real.rpow_sub hV, Real.rpow_one, inv_div]
  field_simp [hV.ne']

/-- A count hypothesis on any nonempty subset of a crossing interval bounds its
    size. The ordered midpoint count includes the constant triples. -/
theorem crossing_bound (A : Finset ℕ) {n m : ℕ} {α : ℝ} (ha : A.Nonempty)
    (hA : A ⊆ Finset.Icc 1 n) (hα : 0 ≤ α) (he : 2^m * r 3 n = n)
    (hcount : incidenceRatio A ≤ (2:ℝ)^(α*(m:ℝ)^2)) :
    (A.card : ℝ) ≤ 131584 * n * ((1:ℝ)/2^m)^(1-2*sqrt (2*α)) := by
  let V : ℝ := (2:ℝ)^m
  let s := 2*sqrt (2*α)
  let Q := incidenceRatio A
  have hV : 0 < V := by dsimp [V]; positivity
  have hQ : 0 < Q := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left _ _)
  have hlog := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hQ).2 hcount
  have hsqrt : sqrt (2*logb 2 Q) ≤ sqrt (2*α)*(m:ℝ) := calc
    sqrt (2*logb 2 Q) ≤ sqrt ((2*α)*(m:ℝ)^2) := Real.sqrt_le_sqrt (by linarith only [hlog])
    _ = sqrt (2*α)*(m:ℝ) := by rw [Real.sqrt_mul (by positivity : 0 ≤ 2*α), Real.sqrt_sq (by positivity : 0 ≤ (m:ℝ))]
  have hden : (2:ℝ)^(2*sqrt (2*logb 2 Q)) ≤ V^s := calc
    (2:ℝ)^(2*sqrt (2*logb 2 Q)) ≤ (2:ℝ)^((m:ℝ)*s) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [s]; linarith only [hsqrt])
    _ = V^s := by rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2), Real.rpow_natCast]
  obtain ⟨B, hB, hfree, hh⟩ := extraction A ha
  have hBr : B.card ≤ r 3 n := card_le_maxCard (hB.trans hA) hfree
  have hBr' : (B.card : ℝ) ≤ (r 3 n : ℝ) := by exact_mod_cast hBr
  have hj : ((1:ℝ)/131584) * A.card ≤ (B.card : ℝ)*(2:ℝ)^(2*sqrt (2*logb 2 Q)) :=
    (div_le_iff₀ (by positivity)).mp hh
  have hlow := hj.trans (mul_le_mul hBr' hden (by positivity) (by positivity))
  have he' : V*(r 3 n : ℝ) = n := by dsimp [V]; exact_mod_cast he
  calc
    (A.card : ℝ) ≤ 131584 * (r 3 n : ℝ) * V^s := by linarith only [hlow]
    _ = 131584 * (V * (r 3 n : ℝ)) * ((1:ℝ)/V)^(1-s) := by
      rw [← density_identity hV s]; ring
    _ = 131584 * n * ((1:ℝ)/2^m)^(1-2*sqrt (2*α)) := by rw [he']

/-- Applying the count condition to a four-free extremizer gives the same bound for r₄. -/
theorem four_crossing_bound {n m : ℕ} {α : ℝ} (hα : 0 ≤ α) (he : 2^m*r 3 n = n)
    (hA : ∃ A : Finset ℕ, A.Nonempty ∧ A ⊆ Finset.Icc 1 n ∧
      (A : Set ℕ).IsAPOfLengthFree (4:ℕ) ∧ A.card = r 4 n ∧
      incidenceRatio A ≤ (2:ℝ)^(α*(m:ℝ)^2)) :
    (r 4 n : ℝ) ≤ 131584 * n * ((1:ℝ)/2^m)^(1-2*sqrt (2*α)) := by
  obtain ⟨A, ha, hs, _, hc, hr⟩ := hA
  simpa only [hc] using crossing_bound A ha hs hα he hr

theorem exponent_above_half {α : ℝ} (hα : 0 ≤ α) (h : α < 1/32) :
    1/2 < 1-2*sqrt (2*α) := by
  have hsq := Real.sq_sqrt (show 0 ≤ 2*α by positivity)
  have hpos := Real.sqrt_nonneg (2*α)
  by_contra! hh
  have hprod : 0 ≤ (sqrt (2*α)-1/4)*(sqrt (2*α)+1/4) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith only [h, hsq, hprod]

end PRNCrossingDichotomy

#print axioms PRNBoxVariance.box_variance

#print axioms PRNBoxConcentration.central_card_three_quarters

#print axioms PRNCentralBins.central_band

#print axioms PRNConcentratedShell.dense_concentrated_floor

#print axioms PRNCrossingDichotomy.four_crossing_bound

#print axioms PRNCrossingDichotomy.exponent_above_half
