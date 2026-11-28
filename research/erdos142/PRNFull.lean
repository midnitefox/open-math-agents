import PRNGeometryGain

/-! An explicit finite version of Proposition 6.7 of Cosmin Pohoata and Oliver Roche-Newton, including the fourth-root logarithmic factor. See https://arxiv.org/abs/1905.08457 . -/

/- Parameter bounds for retaining the logarithmic gain in the
Pohoata–Roche-Newton extraction estimate. -/

namespace PRNParameters

theorem gain_parameters (Q : ℝ) (hQ : 2 ≤ Q) :
    let ℓ := level Q
    let d := dimension ℓ
    let k := band ℓ
    Real.sqrt (d : ℝ) ≤ ((2^k : ℕ) : ℝ)^2 ∧
      Real.sqrt (Real.sqrt (Real.logb 2 Q)) ≤ Real.sqrt (d : ℝ) := by
  let ℓ := level Q
  let d := dimension ℓ
  let k := band ℓ
  obtain ⟨hd,_,hprod,_,_⟩ := rounded_parameters Q hQ
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d from hd)
  have hdk : (ℓ : ℝ)+1 ≤ (d : ℝ)*(k : ℝ) := by exact_mod_cast hprod
  have hroot := Real.sq_sqrt (show 0 ≤ 2*(ℓ : ℝ) by positivity)
  have hceil : (d : ℝ) < Real.sqrt (2*(ℓ : ℝ))+1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hsq := mul_self_lt_mul_self (show 0 ≤ (d : ℝ)-1 by linarith)
    (show (d : ℝ)-1 < Real.sqrt (2*(ℓ : ℝ)) by linarith)
  have hdim : d ≤ 2*k+1 := by
    by_contra! h
    have hlarge : 2*(k : ℝ)+2 ≤ (d : ℝ) := by exact_mod_cast (show 2*k+2 ≤ d by omega)
    have hgap := mul_nonneg (show 0 ≤ (d : ℝ) by positivity) (sub_nonneg.mpr hlarge)
    nlinarith only [hroot,hsq,hdk,hgap]
  have hb : d ≤ (2^k : ℕ)^2 := calc
    _ ≤ 2*k+1 := hdim
    _ ≤ 2^(2*k) := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := 2*k))
    _ = _ := by rw [Nat.mul_comm 2 k,pow_mul]
  constructor
  · apply le_trans (b := (d : ℝ))
    · apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (Nat.cast_nonneg d : (0:ℝ) ≤ d)]⟩
    · exact_mod_cast hb
  · apply Real.sqrt_le_sqrt
    have hell : Real.logb 2 Q ≤ (ℓ : ℝ) := Nat.le_ceil _
    have hℓ : (0:ℝ) ≤ ℓ := Nat.cast_nonneg _
    have hcomp : Real.logb 2 Q ≤ 2*(ℓ:ℝ) := by linarith only [hell,hℓ]
    exact (Real.sqrt_le_sqrt hcomp).trans (Nat.le_ceil _)

end PRNParameters

/- The concentrated-shell variant of the finite Pohoata–Roche-Newton balance.
The gain in the shell density survives unchanged after rescaling the sampled
population and the exceptional triples by the same factor. -/

namespace PRNGainBalance

theorem balance {a b s t P W Q : ℝ} {d k ℓ : ℕ}
    (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 0 < P) (hW : 0 ≤ W)
    (hsample : a*s*P ≤ P^2*b + t*s*W)
    (hshell : P*Real.sqrt d ≤ 2050*(2:ℝ)^(d+2*k)*s) (ht : t ≤ Q*a)
    (hcut : W*(2:ℝ)^(ℓ+1) ≤ P) (hQ : Q ≤ (2:ℝ)^ℓ)
    (hround : (d:ℝ)+2*(k:ℝ) ≤ 2*Real.sqrt (2*Real.logb 2 Q)+8) :
    ((1:ℝ)/1049600)*a*Real.sqrt d / (2:ℝ)^(2*Real.sqrt (2*Real.logb 2 Q)) ≤ b := by
  let g := ((257:ℝ)/2050)*Real.sqrt d
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hg : 0 < g := by dsimp [g]; positivity
  have cancel (x : ℝ) : (x*g)*(s/g) = x*s := by field_simp [hg.ne'] <;> ring
  have sample : (a*g)*(s/g)*P ≤ P^2*b + (t*g)*(s/g)*W := by
    simpa only [cancel] using hsample
  have shell : P ≤ 257*(2:ℝ)^(d+2*k)*(s/g) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hg).2
    dsimp [g]
    nlinarith only [hshell]
  have triples : t*g ≤ Q*(a*g) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right ht hg.le
  have h := PRNBalance.balance (mul_nonneg ha hg.le) hb hP hW sample shell triples
    hcut hQ hround
  calc
    _ = ((1:ℝ)/131584)*(a*g) / (2:ℝ)^(2*Real.sqrt (2*Real.logb 2 Q)) := by
      dsimp [g]
      ring
    _ ≤ b := h

/-- Finite-count form with the real concentrated-shell density. -/
theorem balance_nat {a b s t p w d k ℓ : ℕ} {Q : ℝ}
    (hd : 0 < d) (hp : 0 < p)
    (hsample : a*s*p^d ≤ p^(2*d)*b + t*s*(8*w)^d)
    (hshell : (p:ℝ)^d*Real.sqrt d ≤ 2050*(2:ℝ)^(d+2*k)*(s:ℝ))
    (ht : (t:ℝ) ≤ Q*a) (hcut : (8*w)^d*2^(ℓ+1) ≤ p^d) (hQ : Q ≤ (2:ℝ)^ℓ)
    (hround : (d:ℝ)+2*(k:ℝ) ≤ 2*Real.sqrt (2*Real.logb 2 Q)+8) :
    ((1:ℝ)/1049600)*(a:ℝ)*Real.sqrt d / (2:ℝ)^(2*Real.sqrt (2*Real.logb 2 Q)) ≤ b := by
  have he : p^(2*d) = (p^d)^2 := by rw [Nat.mul_comm 2 d, pow_mul]
  rw [he] at hsample
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  refine balance (a := (a:ℝ)) (b := (b:ℝ)) (t := (t:ℝ)) (s := (s:ℝ))
    (P := (p:ℝ)^d) (W := (8*(w:ℝ))^d) (d := d) (k := k) (ℓ := ℓ)
    hd (by positivity) (by positivity) (by positivity) (by positivity) ?_ hshell ht ?_ hQ hround
  · exact_mod_cast hsample
  · exact_mod_cast hcut

end PRNGainBalance

namespace PRNFull

open Finset PRNParameters PRNExtraction PRNFiniteSampling

/-- Every nonempty finite set of natural numbers has a three-free subset with the
logarithmic gain in Proposition 6.7 of Pohoata and Roche-Newton. -/
theorem extraction_with_gain (A : Finset ℕ) (ha : A.Nonempty) :
    let Q := max (2:ℝ) (((orderedMidpoints A).card : ℝ) / A.card)
    ∃ B ⊆ A, (B : Set ℕ).IsAPOfLengthFree 3 ∧
      ((1:ℝ)/1049600)*A.card*Real.sqrt (Real.sqrt (Real.logb 2 Q)) /
        (2:ℝ)^(2*Real.sqrt (2*Real.logb 2 Q)) ≤ B.card := by
  classical
  let Q := max (2:ℝ) ((orderedMidpoints A).card / (A.card : ℝ))
  let ℓ := level Q
  let d := dimension ℓ
  let k := band ℓ
  obtain ⟨hd,_,hdk,hQ,hround⟩ := rounded_parameters Q (le_max_left _ _)
  obtain ⟨hscale,hgain⟩ := PRNParameters.gain_parameters Q (le_max_left _ _)
  have hscale' : Real.sqrt (d:ℝ) ≤ ((2:ℝ)^k)^2 := by exact_mod_cast hscale
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max (8*2^k) (A.max' ha + 1))
  letI : Fact p.Prime := ⟨hprime⟩
  have hpk : 8*2^k ≤ p := (le_max_left _ _).trans hp
  have hA (x) (hx : x∈A) : x<p :=
    ((Nat.lt_succ_of_le (A.le_max' x hx)).trans_le ((le_max_right _ _).trans hp))
  let w := p/(8*2^k)
  have hw : 0<w := (PRNShellDensity.floor_radius hpk).1
  obtain ⟨lo,S,hS,hs⟩ := PRNConcentratedShell.dense_concentrated_floor (d := d) hd hpk hscale'
  obtain ⟨B,hB,hf,hbasic⟩ := PRNAffineExtraction.affine_shell (w := w) hw A hA S hS
  refine ⟨B,hB,hf,?_⟩
  have hshell : (p:ℝ)^d * Real.sqrt d ≤ 2050*(2:ℝ)^(d+2*k)*S.card := hs.trans_eq (by
    rw [pow_add,show 2*k=k*2 by omega,pow_mul]; ring)
  have hsmall : (8*w) * 2^k ≤ p := by
    simpa only [w, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.div_mul_le_self p (8*2^k)
  have hcut : (8*w)^d*2^(ℓ+1) ≤ p^d := calc
    _ ≤ (8*w)^d*2^(k*d) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2)
      (hdk.trans_eq (Nat.mul_comm _ _)))
    _ = ((8*w)*2^k)^d := by rw [pow_mul (2:ℕ) k d, ← mul_pow]
    _ ≤ _ := Nat.pow_le_pow_left hsmall d
  have hpos : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hratio : (((orderedMidpoints A).card : ℝ)/A.card) ≤ Q := le_max_right _ _
  have hsub : (edges A).card ≤ (orderedMidpoints A).card := by
    apply card_le_card
    intro e he
    obtain ⟨hA',h⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hA',h.2⟩
  have hT : ((edges A).card : ℝ) ≤ Q*A.card :=
    (show ((edges A).card:ℝ) ≤ (orderedMidpoints A).card by exact_mod_cast hsub).trans
      ((div_le_iff₀ hpos).mp hratio)
  have hsample : A.card*S.card*p^d ≤ p^(2*d)*B.card + (edges A).card*S.card*(8*w)^d := by
    simpa only [two_mul, pow_add, Nat.mul_assoc] using hbasic
  have hbig := PRNGainBalance.balance_nat hd hprime.pos hsample hshell hT hcut hQ hround
  apply le_trans _ hbig
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left hgain (by positivity)

end PRNFull

/- Transfer the Pohoata–Roche-Newton extraction bound from finite subsets
of the natural numbers to finite sets of arbitrary integers. Translation
preserves the ordered endpoint pairs, including the diagonal. -/

namespace PRNIntegerTransfer

open Finset

def shift (m : ℤ) : ℕ ↪ ℤ where
  toFun x := m + (x:ℤ)
  inj' := by
    intro x y h
    change m + (x:ℤ) = m + (y:ℤ) at h
    omega

def orderedMidpoints (A : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter fun p => ∃ w ∈ A, p.1+p.2 = 2*w

/-- The ordered pairs correspond under translating both endpoints. -/
theorem orderedMidpoints_map (m : ℤ) (N : Finset ℕ) :
    orderedMidpoints (N.map (shift m)) =
      (PRNExtraction.orderedMidpoints N).map ((shift m).prodMap (shift m)) := by
  classical
  ext p
  constructor
  · rcases p with ⟨u,v⟩
    intro hp
    obtain ⟨huv,w,hw,h⟩ := mem_filter.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
    change (m+(x:ℤ))+(m+(y:ℤ)) = 2*(m+(j:ℤ)) at h
    have hxy : x+y = 2*j := by omega
    exact mem_map.mpr ⟨(x,y), mem_filter.mpr
      ⟨mem_product.mpr ⟨hx,hy⟩,j,hj,hxy⟩,rfl⟩
  · intro hp
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_map.mp hp
    obtain ⟨hprod,j,hj,h⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hprod
    change x+y = 2*j at h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_map.mpr ⟨x,hx,rfl⟩,
      mem_map.mpr ⟨y,hy,rfl⟩⟩,shift m j,mem_map.mpr ⟨j,hj,rfl⟩,?_⟩
    change (m+(x:ℤ))+(m+(y:ℤ)) = 2*(m+(j:ℤ))
    omega

theorem threeAPFree_map (m : ℤ) (N : Finset ℕ) (hf : ThreeAPFree (N : Set ℕ)) :
    ThreeAPFree (N.map (shift m) : Set ℤ) := by
  intro x hx y hy z hz h
  obtain ⟨a,ha,rfl⟩ := mem_map.mp (show x ∈ N.map (shift m) from hx)
  obtain ⟨b,hb,rfl⟩ := mem_map.mp (show y ∈ N.map (shift m) from hy)
  obtain ⟨c,hc,rfl⟩ := mem_map.mp (show z ∈ N.map (shift m) from hz)
  change (m+(a:ℤ))+(m+(c:ℤ)) = (m+(b:ℤ))+(m+(b:ℤ)) at h
  exact congrArg (shift m) (hf ha hb hc (by omega : a+c=b+b))

/-- Subtraction of the least element is inverse to shift on A. -/
theorem translated_min (A : Finset ℤ) (ha : A.Nonempty) :
    ∃ N : Finset ℕ, N.Nonempty ∧ N.map (shift (A.min' ha)) = A := by
  classical
  let m := A.min' ha
  let f (x : ℤ) := (x-m).toNat
  have hback (x : ℤ) (hx : x ∈ A) : shift m (f x) = x := by
    change m+((x-m).toNat:ℤ) = x
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (A.min'_le x hx))]
    omega
  refine ⟨A.image f, ha.image f, ?_⟩
  change (A.image f).map (shift m) = A
  ext x
  constructor
  · intro hx
    obtain ⟨n,hn,rfl⟩ := mem_map.mp hx
    obtain ⟨y,hy,h⟩ := mem_image.mp hn
    rwa [← h, hback y hy]
  · intro hx
    exact mem_map.mpr ⟨f x, mem_image_of_mem _ hx, hback x hx⟩

/-- Extraction with the fourth-root logarithmic gain for integer sets. -/
theorem extraction_with_gain (A : Finset ℤ) (ha : A.Nonempty) :
    let Q := max (2:ℝ) (((orderedMidpoints A).card:ℝ)/A.card)
    ∃ B ⊆ A, ThreeAPFree (B : Set ℤ) ∧
      ((1:ℝ)/1049600)*A.card*Real.sqrt (Real.sqrt (Real.logb 2 Q)) /
        (2:ℝ)^(2*Real.sqrt (2*Real.logb 2 Q)) ≤ B.card := by
  classical
  let m := A.min' ha
  obtain ⟨N,hN,hmap⟩ := translated_min A ha
  change N.map (shift m) = A at hmap
  obtain ⟨B,hBA,hfree,hlarge⟩ := PRNFull.extraction_with_gain N hN
  have hc : A.card = N.card := (congrArg card hmap.symm).trans (card_map _)
  have hp : (orderedMidpoints A).card = (PRNExtraction.orderedMidpoints N).card := calc
    _ = (orderedMidpoints (N.map (shift m))).card := congrArg (fun T => (orderedMidpoints T).card) hmap.symm
    _ = _ := by rw [orderedMidpoints_map, card_map]
  refine ⟨B.map (shift m), ?_, threeAPFree_map m B (DyadicCross.free_iff.mp hfree), ?_⟩
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hx
    exact hmap ▸ (show shift m b ∈ N.map (shift m) from mem_map.mpr ⟨b,hBA hb,rfl⟩)
  · simpa only [hp,hc,card_map] using hlarge

end PRNIntegerTransfer

/- Inverting the finite extraction bound of Pohoata–Roche-Newton, Proposition
    6.7, as developed by M3r1al in notes 207197 and 208291 and reduction PR 43305.
    The conclusion applies at every interval length. -/

namespace PRNInverseIncidence

open Real Erdos142 PRNExtraction PRNCrossingDichotomy
open OMA.R_Erdos142_erdos_142_variants_lower_R2

/-- A set much larger than the interval's three-free maximum must have a high
    ratio of ordered midpoint triples to points, with the ratio floored at two. -/
theorem dense_forces_incidence {n : ℕ} {A : Finset ℕ} {s : ℝ} (ha : A.Nonempty)
    (hA : A ⊆ Finset.Icc 1 n) (hs : 0 ≤ s)
    (hlarge : 131584*(r 3 n : ℝ)*(2:ℝ)^s ≤ A.card) :
    (2:ℝ)^(s^2/8) ≤ incidenceRatio A := by
  let Q := incidenceRatio A
  let L := logb 2 Q
  let U := (2:ℝ)^(2*sqrt (2*L))
  have htwo : 2 ≤ Q := le_max_left _ _
  have hQ : 0 < Q := by linarith
  have hL : 0 ≤ L := (Real.logb_nonneg_iff (by norm_num : (1:ℝ)<2) hQ).2 (by linarith)
  have hU : 0 < U := by dsimp [U]; positivity
  have hcard : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  obtain ⟨B, hB, hf, hsmall⟩ := extraction A ha
  have hBr : B.card ≤ r 3 n := card_le_maxCard (hB.trans hA) hf
  have hBr' : (B.card : ℝ) ≤ (r 3 n : ℝ) := by exact_mod_cast hBr
  have hfrac : ((1:ℝ)/131584)*A.card/U ≤ (r 3 n : ℝ) := hsmall.trans hBr'
  have hr : (0:ℝ) < r 3 n := lt_of_lt_of_le (by positivity) hfrac
  have hcap := (div_le_iff₀ hU).mp hfrac
  have hcmp : (131584*(r 3 n : ℝ))*(2:ℝ)^s ≤ (131584*(r 3 n : ℝ))*U :=
    hlarge.trans (by linarith only [hcap])
  have hp : (2:ℝ)^s ≤ U := le_of_mul_le_mul_left hcmp (by positivity)
  have hroot : s ≤ 2*sqrt (2*L) := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp hp
  have hsquare : s^2 ≤ (2*sqrt (2*L))^2 := by gcongr
  have hsq := Real.sq_sqrt (show 0 ≤ 2*L by positivity)
  apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) hQ).mp
  change s^2/8 ≤ L
  nlinarith only [hsquare, hsq]

end PRNInverseIncidence

#print axioms PRNParameters.gain_parameters

#print axioms PRNGainBalance.balance_nat

#print axioms PRNFull.extraction_with_gain

#print axioms PRNIntegerTransfer.orderedMidpoints_map

#print axioms PRNIntegerTransfer.extraction_with_gain

#print axioms PRNInverseIncidence.dense_forces_incidence
