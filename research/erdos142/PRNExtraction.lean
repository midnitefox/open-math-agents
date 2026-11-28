import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1
import Mathlib

/-! An integer-shell proof of the incidence-sensitive three-term AP extraction bound. Inspired by Proposition 6.7 of Cosmin Pohoata and Oliver Roche-Newton, https://arxiv.org/abs/1905.08457 , and by @M3r1al’s proposed reduction #43305 and desk note #208291. This proof discards the logarithmic gain in the paper. -/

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

end DyadicCross

/-
Finite sampling and deletion for the extraction argument of Pohoata and
Roche-Newton, Proposition 6.7, and Left to Solve note 208291 by M3r1al.
The shell geometry and the quantitative estimate on its short differences
are separate inputs.
-/

namespace PRNFiniteSampling

open Finset

/-- Each nonconstant triple appears once, through its increasing endpoints. -/
def edges (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun e => e.1 < e.2 ∧ ∃ y ∈ A, e.1+e.2=2*y

theorem edges_mono {A B : Finset ℕ} (h : A ⊆ B) : edges A ⊆ edges B := by
  intro e he
  obtain ⟨hends,hlt,y,hy,hmid⟩ := mem_filter.mp he
  obtain ⟨hl,hr⟩ := mem_product.mp hends
  exact mem_filter.mpr ⟨mem_product.mpr ⟨h hl,h hr⟩,hlt,y,h hy,hmid⟩

theorem erase_left (W : Finset ℕ) : ∃ B ⊆ W,
    (B : Set ℕ).IsAPOfLengthFree 3 ∧ W.card ≤ B.card+(edges W).card := by
  let dropped := (edges W).image Prod.fst
  let B := W \ dropped
  refine ⟨B,sdiff_subset, DyadicCross.free_iff.mpr ?_, ?_⟩
  · have no {x y z : ℕ} (hx : x∈B) (hy : y∈B) (hz : z∈B)
        (hlt : x<z) (he : x+z=2*y) : False := by
      have h : (x,z) ∈ edges W := mem_filter.mpr
        ⟨mem_product.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hz).1⟩,hlt,y,(mem_sdiff.mp hy).1,he⟩
      exact (mem_sdiff.mp hx).2 (mem_image_of_mem Prod.fst h)
    intro a ha b hb c hc he
    rcases lt_trichotomy a b with h | h | h
    · exact (no ha hb hc (by omega) (by omega)).elim
    · exact h
    · exact (no hc hb ha (by omega) (by omega)).elim
  · have ht := card_sdiff_add_card_inter W dropped
    have hu := (card_le_card inter_subset_right : (W ∩ dropped).card ≤ dropped.card)
    have hd : dropped.card ≤ (edges W).card := card_image_le
    dsimp only [B]
    omega

/-- Count the incidences of a bounded family in the two possible orders. -/
private theorem count_occurrences {X Ω : Type*} [DecidableEq X]
    (A : Finset X) (samples : Finset Ω) (W : Ω → Finset X)
    (hsub : ∀ w ∈ samples, W w ⊆ A) :
    (∑ x ∈ A, (samples.filter fun w => x ∈ W w).card) =
      ∑ w ∈ samples, (W w).card := by
  classical
  calc
    _ = ∑ w ∈ samples, (A.filter fun x => x ∈ W w).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x w => x ∈ W w)
    _ = _ := by
      apply sum_congr rfl
      intro w hw
      rw [filter_mem_eq_inter, inter_eq_right.mpr (hsub w hw)]

/-- If every point is retained at least `hits` times and every original
nonconstant triple survives at most `bad` times, one retained subset,
after deletion, satisfies this exact integer first-moment inequality. -/
theorem extract {Ω : Type*} (samples : Finset Ω) (hne : samples.Nonempty)
    (A : Finset ℕ) (W : Ω → Finset ℕ) (hsub : ∀ w ∈ samples, W w ⊆ A)
    (hits bad : ℕ) (hvertex : ∀ x∈A, hits ≤ (samples.filter fun w => x∈W w).card)
    (hedge : ∀ e ∈ edges A, (samples.filter fun w => e∈edges (W w)).card ≤ bad) :
    ∃ B ⊆ A, (B : Set ℕ).IsAPOfLengthFree 3 ∧
      A.card*hits ≤ samples.card*B.card+(edges A).card*bad := by
  classical
  choose B hBW hfree hb using fun w : Ω => erase_left (W w)
  obtain ⟨v,hv,hmax⟩ := samples.exists_max_image (fun w => (B w).card) hne
  refine ⟨B v,(hBW v).trans (hsub v hv), hfree v, ?_⟩
  have hbad : (∑ w ∈ samples, (edges (W w)).card) ≤ (edges A).card*bad := calc
    _ = _ := (count_occurrences (edges A) samples (fun w => edges (W w))
      (fun w hw => edges_mono (hsub w hw))).symm
    _ ≤ ∑ _e ∈ edges A, bad := sum_le_sum hedge
    _ = _ := by simp
  calc
    _ = ∑ _x ∈ A, hits := by simp
    _ ≤ _ := sum_le_sum hvertex
    _ = ∑ w ∈ samples, (W w).card := count_occurrences A samples W hsub
    _ ≤ ∑ w ∈ samples, ((B v).card+(edges (W w)).card) :=
      sum_le_sum fun w hw => (hb w).trans (Nat.add_le_add_right (hmax w hw) _)
    _ = samples.card*(B v).card + ∑ w ∈ samples, (edges (W w)).card := by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_left hbad _

/-- Sampling an affine map at a middle point and evaluating its linear part
on a nonzero step gives two independently uniform vectors. -/
def midpointStep {K I : Type*} [Field K] (x d : K) (hd : d ≠ 0) :
    ((I → K) × (I → K)) ≃ ((I → K) × (I → K)) where
  toFun w := (fun i => x*w.1 i+w.2 i, fun i => d*w.1 i)
  invFun z := (fun i => z.2 i/d, fun i => z.1 i-x*(z.2 i/d))
  left_inv w := by
    apply Prod.ext <;> funext i <;> dsimp <;> field_simp [hd] <;> ring
  right_inv z := by
    apply Prod.ext <;> funext i <;> dsimp <;> field_simp [hd] <;> ring

theorem card_affine_hits {K I : Type*} [Field K] [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K] (x d : K) (hd : d ≠ 0) (S V : Finset (I → K)) :
    (univ.filter fun w : (I → K) × (I → K) =>
      (fun i => x*w.1 i+w.2 i) ∈ S ∧ (fun i => d*w.1 i) ∈ V).card = S.card*V.card := by
  classical
  let e := midpointStep (I := I) x d hd
  have h : (univ.filter fun w : (I → K) × (I → K) =>
      (fun i => x*w.1 i+w.2 i) ∈ S ∧ (fun i => d*w.1 i) ∈ V) =
      (S ×ˢ V).map e.symm.toEmbedding := by
    ext w
    simp only [mem_filter,mem_univ,true_and,mem_map_equiv,Equiv.symm_symm,mem_product] <;> rfl
  rw [h,card_map,card_product]

end PRNFiniteSampling

/-
Integer shell geometry for the extraction argument of Pohoata and Roche-Newton
(Proposition 6.7), following M3r1al's finite half-box in Left to Solve note
208291. The integer shell width is `d*w²`. To count short vectors, divide
each absolute coordinate by `w` and encode the quotients by stars and bars.
-/

namespace PRNIntegerShell

open Finset

def energy {d p : ℕ} (x : Fin d → ZMod p) : ℕ := ∑ i, (x i).val^2

def Half {d p : ℕ} (x : Fin d → ZMod p) : Prop := ∀ i, 2*(x i).val < p

/-- A modular midpoint in the half-box lifts to an ordinary midpoint. -/
theorem lift_midpoint {d p : ℕ} [NeZero p] {x y z : Fin d → ZMod p}
    (hx : Half x) (hy : Half y) (hz : Half z)
    (hm : ∀ i, x i + z i = y i + y i) (i : Fin d) :
    (x i).val + (z i).val = 2*(y i).val := by
  have h := congrArg ZMod.val (hm i)
  rw [ZMod.val_add_of_lt (a := x i) (b := z i) (by have := hx i; have := hz i; omega),
      ZMod.val_add_of_lt (a := y i) (b := y i) (by have := hy i; omega)] at h
  omega

/-- Strictly ordered endpoints and small shell energy are unnecessary:
the same calculation works for every midpoint triple in the same shell. -/
theorem step_l2 {d p w lo : ℕ} [NeZero p] {x y z : Fin d → ZMod p}
    (hx : Half x) (hy : Half y) (hz : Half z) (hm : ∀ i, x i + z i = y i + y i)
    (hlo : lo ≤ energy y) (hxu : energy x ≤ lo+d*w^2) (hzu : energy z ≤ lo+d*w^2) :
    (∑ i, ((z i).val - ((y i).val : ℤ)).natAbs^2) ≤ d*w^2 := by
  have entry (i : Fin d) : 2*((((z i).val - ((y i).val : ℤ)).natAbs)^2+(y i).val^2) =
      (x i).val^2 + (z i).val^2 := by
    have hp := lift_midpoint hx hy hz hm i
    have hp' : ((x i).val : ℤ) = 2*((y i).val : ℤ)-((z i).val : ℤ) := by omega
    have he : (2:ℤ)*(((((z i).val - ((y i).val : ℤ)).natAbs : ℤ))^2+((y i).val : ℤ)^2) =
        ((x i).val : ℤ)^2 + ((z i).val : ℤ)^2 := by
      rw [Int.natCast_natAbs,sq_abs,hp']
      ring
    exact_mod_cast he
  have he := Finset.sum_congr (s₁ := univ) rfl (fun i _ => entry i)
  simp only [← mul_sum, sum_add_distrib] at he
  unfold energy at hlo hxu hzu
  omega

theorem step_l1 {d p w lo : ℕ} [NeZero p] {x y z : Fin d → ZMod p}
    (hx : Half x) (hy : Half y) (hz : Half z) (hm : ∀ i, x i + z i = y i + y i)
    (hlo : lo ≤ energy y) (hxu : energy x ≤ lo+d*w^2) (hzu : energy z ≤ lo+d*w^2) :
    (∑ i, ((z i).val - ((y i).val : ℤ)).natAbs) ≤ d*w := by
  let f (i : Fin d) := ((z i).val - ((y i).val : ℤ)).natAbs
  have hs : (∑ i, f i)^2 ≤ d*(∑ i, f i^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d => (1:ℕ)) f
  have hu := step_l2 hx hy hz hm hlo hxu hzu
  have hsq : (∑ i, f i)^2 ≤ (d*w)^2 := calc
    _ ≤ _ := hs
    _ ≤ d*(d*w^2) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq

private def digits {d : ℕ} (f : Fin d → ℕ) (hf : ∑ i, f i ≤ d) : Sym (Option (Fin d)) d :=
  ⟨Multiset.replicate (d-∑ i, f i) none + ∑ i, Multiset.replicate (f i) (some i), by
    simp only [Multiset.card_add,Multiset.card_replicate,Multiset.card_sum]
    omega⟩

private theorem count_digits {d : ℕ} (f : Fin d → ℕ) (hf : ∑ i, f i ≤ d) (i : Fin d) :
    (digits f hf).val.count (some i) = f i := by
  classical
  simp [digits,Multiset.count_sum',Multiset.count_replicate]

private abbrev Code (d w : ℕ) := (Fin d → Bool × Fin w) × Sym (Option (Fin d)) d

private def decode {d w : ℕ} (c : Code d w) (i : Fin d) : ℤ :=
  let n : ℕ := w*c.2.val.count (some i)+(c.1 i).2.val
  if (c.1 i).1 then -(n:ℤ) else (n:ℤ)

/-- A single finite list covering every integer vector of ℓ¹ norm at most
`d*w`. Codes with spare quotient slots use the distinguished symbol `none`. -/
noncomputable def shortVectors (d w : ℕ) : Finset (Fin d → ℤ) :=
  univ.image (@decode d w)

theorem mem_shortVectors {d w : ℕ} (hw : 0 < w) (v : Fin d → ℤ)
    (hs : (∑ i, (v i).natAbs) ≤ d*w) : v ∈ shortVectors d w := by
  let q (i : Fin d) := (v i).natAbs / w
  have hq : (∑ i, q i) ≤ d := by
    apply le_of_mul_le_mul_left _ hw
    calc
      w * (∑ i, q i) = ∑ i, w*q i := by rw [mul_sum]
      _ ≤ ∑ i, (v i).natAbs := sum_le_sum fun i _ => Nat.mul_div_le _ _
      _ ≤ w*d := by simpa [mul_comm] using hs
  let e (i : Fin d) : Bool × Fin w :=
    (decide (v i < 0), ⟨(v i).natAbs % w, Nat.mod_lt _ hw⟩)
  refine mem_image.mpr ⟨(e,digits q hq), mem_univ _, ?_⟩
  funext i
  simp only [decode,e,count_digits,q,Nat.div_add_mod,Int.natCast_natAbs]
  by_cases h : v i < 0
  · simp [h,abs_of_neg h]
  · simp [h,abs_of_nonneg (le_of_not_gt h)]

theorem card_shortVectors (d w : ℕ) : (shortVectors d w).card ≤ (8*w)^d := by
  calc
    _ ≤ (univ : Finset (Code d w)).card := card_image_le
    _ = (2*w)^d * (2*d).choose d := by
      have hcount : d+1+d-1=2*d := by omega
      simp [Code,Fintype.card_fun,Sym.card_sym_eq_choose,hcount]
    _ ≤ (2*w)^d * 2^(2*d) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = _ := by rw [pow_mul, ← mul_pow]; congr 1 <;> ring

/-- The set of possible short steps after reducing the integer list modulo p. -/
noncomputable def shortSteps (p d w : ℕ) : Finset (Fin d → ZMod p) :=
  (shortVectors d w).image fun v i => (v i : ZMod p)

theorem card_shortSteps (p d w : ℕ) : (shortSteps p d w).card ≤ (8*w)^d :=
  card_image_le.trans (card_shortVectors d w)

theorem step_mem_shortSteps {d p w lo : ℕ} [NeZero p] (hw : 0<w) {x y z : Fin d → ZMod p}
    (hx : Half x) (hy : Half y) (hz : Half z) (hm : ∀ i, x i + z i = y i + y i)
    (hlo : lo ≤ energy y) (hxu : energy x ≤ lo+d*w^2) (hzu : energy z ≤ lo+d*w^2) :
    (fun i => z i - y i) ∈ shortSteps p d w := by
  apply mem_image.mpr
  refine ⟨_, mem_shortVectors hw _ (step_l1 hx hy hz hm hlo hxu hzu), ?_⟩
  funext i
  simp [ZMod.natCast_zmod_val]

end PRNIntegerShell

/- Finite shell density for the Pohoata–Roche-Newton extraction argument,
    using the half-box construction described by M3r1al in note 208291. -/

namespace PRNShellDensity

open Finset PRNIntegerShell

/-- The lower half of each modular coordinate has at least half the residues. -/
theorem half_box (d p : ℕ) (hp : 0 < p) :
    ∃ B : Finset (Fin d → ZMod p), (∀ z ∈ B, Half z) ∧ p^d ≤ 2^d * B.card := by
  classical
  let m := (p+1)/2
  let lift (a : Fin d → Fin m) : Fin d → ZMod p := fun i => ((a i).val : ZMod p)
  have hval (a : Fin d → Fin m) (i : Fin d) : (lift a i).val = (a i).val := by
    have h := (a i).isLt
    dsimp [m] at h
    exact ZMod.val_natCast_of_lt (by omega)
  have hinj : Function.Injective lift := by
    intro a b h
    funext i
    apply Fin.ext
    simpa only [hval] using congrArg (fun f : Fin d → ZMod p => (f i).val) h
  let B := (univ : Finset (Fin d → Fin m)).image lift
  have hc : B.card = m^d := by
    dsimp [B]
    rw [card_image_of_injective _ hinj]
    simp
  refine ⟨B, ?_, ?_⟩
  · intro z hz i
    obtain ⟨a, _, rfl⟩ := mem_image.mp hz
    rw [hval]
    have h := (a i).isLt
    dsimp [m] at h
    omega
  · rw [hc, ← mul_pow]
    exact Nat.pow_le_pow_left (by dsimp [m]; omega) d

/-- Pigeonhole the ordinary integer energy into consecutive bands of width d*w². -/
theorem dense_shell {d k p w : ℕ} (hd : 0 < d) (hw : 0 < w) (hp : 0 < p)
    (hbound : p ≤ 16 * 2^k * w) : ∃ (lo : ℕ) (S : Finset (Fin d → ZMod p)),
    (∀ z ∈ S, Half z ∧ lo ≤ energy z ∧ energy z ≤ lo+d*w^2) ∧
    p^d ≤ 2^d * 257 * (2^k)^2 * S.card := by
  classical
  obtain ⟨B, hhalf, hcard⟩ := half_box d p hp
  let width := d*w^2
  let bins := 257*(2^k)^2
  have hwidth : 0 < width := by dsimp [width]; positivity
  have hbins : 0 < bins := by dsimp [bins]; positivity
  have maps {z : Fin d → ZMod p} (hz : z ∈ B) : energy z / width < bins := by
    apply (Nat.div_lt_iff_lt_mul hwidth).2
    have hcoeff : 256*(2^k)^2 < bins := by
      dsimp [bins]
      exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    calc
      energy z ≤ ∑ _i : Fin d, p^2 := Finset.sum_le_sum (fun i _ =>
        Nat.pow_le_pow_left (by have := hhalf z hz i; omega) 2)
      _ = d*p^2 := by simp
      _ ≤ d*(16*2^k*w)^2 := Nat.mul_le_mul_left d (Nat.pow_le_pow_left hbound 2)
      _ = (256*(2^k)^2)*width := by dsimp [width]; ring
      _ < bins*width := Nat.mul_lt_mul_of_pos_right hcoeff hwidth
  let fiber (j : ℕ) := B.filter (fun z => energy z / width = j)
  let count (j : ℕ) := (fiber j).card
  obtain ⟨j, _, hmax⟩ := exists_max_image (range bins) count ⟨0, mem_range.mpr hbins⟩
  have hsum : B.card ≤ bins * count j := calc
    B.card = ∑ i ∈ range bins, count i := card_eq_sum_card_fiberwise
      (f := fun z : Fin d → ZMod p => energy z / width) (fun _ hz => mem_range.mpr (maps hz))
    _ ≤ ∑ _i ∈ range bins, count j := sum_le_sum hmax
    _ = bins * count j := by simp
  refine ⟨j*width, fiber j, ?_, ?_⟩
  · intro z hz
    obtain ⟨hB, hq⟩ := mem_filter.mp hz
    change energy z / width = j at hq
    have lo := Nat.div_mul_le_self (energy z) width
    rw [hq] at lo
    have hi := Nat.lt_mul_of_div_lt (show energy z / width < j+1 by omega) hwidth
    rw [Nat.succ_mul] at hi
    exact ⟨hhalf z hB, lo, hi.le⟩
  · calc
      p^d ≤ 2^d * B.card := hcard
      _ ≤ 2^d * (bins * count j) := Nat.mul_le_mul_left _ hsum
      _ = 2^d * 257 * (2^k)^2 * (fiber j).card := by dsimp [bins, count]; ring

/-- The floor radius used in the finite shell construction satisfies both bounds
    as soon as the modulus is at least one radius denominator. -/
theorem floor_radius {p k : ℕ} (h : 8*2^k ≤ p) :
    0 < p/(8*2^k) ∧ p ≤ 16*2^k*(p/(8*2^k)) := by
  let b := 8*2^k
  have hb : 0 < b := by dsimp [b]; positivity
  have hw : 0 < p/b := Nat.div_pos h hb
  have hceil := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (p/b)) hb
  refine ⟨hw, ?_⟩
  calc
    p ≤ (p/b+1)*b := hceil.le
    _ ≤ (2*(p/b))*b := Nat.mul_le_mul_right b (by omega)
    _ = 16*2^k*(p/(8*2^k)) := by dsimp [b]; ring

theorem dense_shell_floor {d k p : ℕ} (hd : 0 < d) (h : 8*2^k ≤ p) :
    ∃ (lo : ℕ) (S : Finset (Fin d → ZMod p)),
      (∀ z ∈ S, Half z ∧ lo ≤ energy z ∧ energy z ≤ lo+d*(p/(8*2^k))^2) ∧
      p^d ≤ 2^d * 257 * (2^k)^2 * S.card := by
  obtain ⟨hw, hbound⟩ := floor_radius h
  have hp : 0 < p := lt_of_lt_of_le (by positivity : 0 < 8*2^k) h
  exact dense_shell hd hw hp hbound

end PRNShellDensity

/- Integer rounding for the finite three-progression extraction parameters in
    Pohoata–Roche-Newton, Proposition 6.7, and Left to Solve note 208291. -/

namespace PRNParameters

noncomputable def level (Q : ℝ) : ℕ := ⌈Real.logb 2 Q⌉₊
noncomputable def dimension (ℓ : ℕ) : ℕ := ⌈Real.sqrt (2*(ℓ : ℝ))⌉₊
noncomputable def band (ℓ : ℕ) : ℕ := ⌈((ℓ : ℝ)+1) / (dimension ℓ : ℝ)⌉₊

/-- The two rounded exponents cover the level and retain the leading constant
    in the square-root loss. Here Q is the ratio bounded by the power of two. -/
theorem rounded_parameters (Q : ℝ) (hQ : 2 ≤ Q) :
    let ℓ := level Q
    let d := dimension ℓ
    let k := band ℓ
    0 < d ∧ 0 < k ∧ ℓ+1 ≤ d*k ∧ Q ≤ (2:ℝ)^ℓ ∧
      (d : ℝ) + 2*(k : ℝ) ≤ 2*Real.sqrt (2*Real.logb 2 Q) + 8 := by
  let L := Real.logb 2 Q
  let ℓ := level Q
  let d := dimension ℓ
  let k := band ℓ
  let u := Real.sqrt (2*(ℓ : ℝ))
  let v := Real.sqrt (2*L)
  have hL : 1 ≤ L := calc
    (1:ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ L := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hQ
  have hell : L ≤ (ℓ : ℝ) := Nat.le_ceil L
  have hell' : (ℓ : ℝ) < L+1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ L)
  have hu : 1 ≤ u := (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith)
  have hv : 1 ≤ v := (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have hd : u ≤ (d : ℝ) := Nat.le_ceil u
  have hd' : (d : ℝ) < u+1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ u)
  have hdpos : 0 < (d : ℝ) := by linarith
  have hk : ((ℓ : ℝ)+1)/(d : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have harg : 0 < ((ℓ : ℝ)+1)/(d : ℝ) := div_pos (by positivity) hdpos
  have hk' : (k : ℝ) < ((ℓ : ℝ)+1)/(d : ℝ)+1 := Nat.ceil_lt_add_one harg.le
  have hprod : (ℓ : ℝ)+1 ≤ (d : ℝ)*(k : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hdpos).mp hk
  have htwo : Q ≤ (2:ℝ)^ℓ := by
    have hp := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
      (by linarith : 0 < Q)).mp hell
    simpa only [Real.rpow_natCast] using hp
  have huv : u ≤ v+1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith, ?_⟩
    have hv2 : v^2 = 2*L := Real.sq_sqrt (by linarith)
    nlinarith only [hell', hv2, hv]
  have huprod := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ u)
  have hu2 : u^2 = 2*(ℓ : ℝ) := Real.sq_sqrt (by positivity)
  have hscale : ((ℓ : ℝ)+1)/(d : ℝ) ≤ (u+2)/2 := by
    apply (div_le_iff₀ hdpos).2
    nlinarith only [huprod, hu2, hu, hd]
  refine ⟨by exact_mod_cast hdpos, by exact_mod_cast (harg.trans_le hk),
    by exact_mod_cast hprod, htwo, ?_⟩
  change (d : ℝ) + 2*(k : ℝ) ≤ 2*v + 8
  linarith only [hd', hk', hscale, huv]

end PRNParameters

/- Balancing the finite sampling estimate of Pohoata–Roche-Newton,
Proposition 6.7, in the normalization of Left to Solve note 208291 and
reduction proposal #43305. The numerical loss is 2 × 257 × 256. -/

namespace PRNBalance

/-- Here P is the size of the ambient finite space and W is the upper
bound on the number of short differences of a point in the shell. -/
theorem balance {a b s t P W Q : ℝ} {d k ℓ : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 0 < P) (hW : 0 ≤ W)
    (hsample : a*s*P ≤ P^2*b + t*s*W)
    (hshell : P ≤ 257*(2:ℝ)^(d+2*k)*s) (ht : t ≤ Q*a)
    (hcut : W*(2:ℝ)^(ℓ+1) ≤ P) (hQ : Q ≤ (2:ℝ)^ℓ)
    (hround : (d:ℝ)+2*(k:ℝ) ≤ 2*Real.sqrt (2*Real.logb 2 Q)+8) :
    ((1:ℝ)/131584)*a / (2:ℝ)^(2*Real.sqrt (2*Real.logb 2 Q)) ≤ b := by
  have hs : 0 < s := by
    by_contra! h
    exact (not_le_of_gt hP) (hshell.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
  have hhalf : 2*Q*W ≤ P := calc
    2*Q*W ≤ 2*(2:ℝ)^ℓ*W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by norm_num)) hW
    _ = W*(2:ℝ)^(ℓ+1) := by rw [pow_succ]; ring
    _ ≤ P := hcut
  have herr : 2*(t*s*W) ≤ a*s*P := calc
    2*(t*s*W) ≤ 2*((Q*a)*s*W) := by gcongr
    _ = a*s*(2*Q*W) := by ring
    _ ≤ a*s*P := mul_le_mul_of_nonneg_left hhalf (mul_nonneg ha hs.le)
  have hkeep : a*s ≤ 2*P*b := by
    by_contra! h
    have hbad := mul_lt_mul_of_pos_right h hP
    nlinarith only [hbad, herr, hsample]
  have hab : a ≤ 514*(2:ℝ)^(d+2*k)*b := by
    have hshell' := mul_le_mul_of_nonneg_right hshell (show 0 ≤ 2*b by positivity)
    by_contra! h
    have hbad := mul_lt_mul_of_pos_right h hs
    nlinarith only [hbad, hshell', hkeep]
  let u := 2*Real.sqrt (2*Real.logb 2 Q)
  have he : ((d+2*k : ℕ) : ℝ) = (d:ℝ)+2*(k:ℝ) := by push_cast <;> ring
  have hpow : (2:ℝ)^(d+2*k) ≤ (2:ℝ)^u * 256 := calc
    (2:ℝ)^(d+2*k) = (2:ℝ)^((d:ℝ)+2*(k:ℝ)) := by rw [← he, Real.rpow_natCast]
    _ ≤ (2:ℝ)^(u+8) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hround
    _ = (2:ℝ)^u * 256 := by rw [Real.rpow_add (by norm_num)]; norm_num
  change ((1:ℝ)/131584)*a / (2:ℝ)^u ≤ b
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) u)).2
  have hfinal := mul_le_mul_of_nonneg_right hpow (show 0 ≤ 514*b by positivity)
  nlinarith only [hab, hfinal]

/-- Finite-cardinality version with the ambient powers in their original form. -/
theorem balance_nat {a b s t p w d k ℓ : ℕ} {Q : ℝ}
    (hp : 0 < p)
    (hsample : a*s*p^d ≤ p^(2*d)*b + t*s*(8*w)^d)
    (hshell : p^d ≤ 257*2^(d+2*k)*s) (ht : (t:ℝ) ≤ Q*a)
    (hcut : (8*w)^d*2^(ℓ+1) ≤ p^d) (hQ : Q ≤ (2:ℝ)^ℓ)
    (hround : (d:ℝ)+2*(k:ℝ) ≤ 2*Real.sqrt (2*Real.logb 2 Q)+8) :
    ((1:ℝ)/131584)*(a:ℝ) / (2:ℝ)^(2*Real.sqrt (2*Real.logb 2 Q)) ≤ b := by
  have he : p^(2*d) = (p^d)^2 := by rw [Nat.mul_comm 2 d, pow_mul]
  rw [he] at hsample
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  refine balance (a := (a:ℝ)) (b := (b:ℝ)) (t := (t:ℝ)) (s := (s:ℝ)) (P := (p:ℝ)^d) (W := (8*(w:ℝ))^d)
    (d := d) (k := k) (ℓ := ℓ) (by positivity) (by positivity)
    (by positivity) (by positivity) ?_ ?_ ht ?_ hQ hround
  · exact_mod_cast hsample
  · exact_mod_cast hshell
  · exact_mod_cast hcut

end PRNBalance

namespace PRNAffineExtraction

open Finset PRNIntegerShell PRNFiniteSampling

private def atPoint {p d : ℕ} (a : ℕ) (u : (Fin d → ZMod p) × (Fin d → ZMod p)) :
    Fin d → ZMod p := fun i => (a : ZMod p) * u.1 i + u.2 i

theorem affine_shell {p d w lo : ℕ} [Fact p.Prime] (hw : 0<w)
    (A : Finset ℕ) (hA : ∀ a ∈ A, a<p) (S : Finset (Fin d → ZMod p))
    (hS : ∀ z ∈ S, Half z ∧ lo ≤ energy z ∧ energy z ≤ lo+d*w^2) :
    ∃ B ⊆ A, (B : Set ℕ).IsAPOfLengthFree 3 ∧
      A.card*(S.card*p^d) ≤ (p^d*p^d)*B.card+(edges A).card*(S.card*(8*w)^d) := by
  classical
  let W := fun u : (Fin d → ZMod p) × (Fin d → ZMod p) => A.filter (fun x => atPoint x u ∈ S)
  have point (a) (ha : a∈A) :
      S.card*p^d ≤ (univ.filter fun u => a∈W u).card := by
    have hc := card_affine_hits (I := Fin d) (a : ZMod p) (1 : ZMod p) one_ne_zero S univ
    have hset : (univ.filter fun u => a ∈ W u) =
        (univ.filter fun u : (Fin d → ZMod p) × (Fin d → ZMod p) =>
          (fun i => (a : ZMod p)*u.1 i+u.2 i) ∈ S) := by
      ext u
      simp [W, ha]
      rfl
    rw [hset]
    simpa [ZMod.card] using hc.ge
  have edge (e) (he : e∈edges A) :
      (univ.filter fun u => e∈edges (W u)).card ≤ S.card*(8*w)^d := by
    obtain ⟨x,z⟩ := e
    obtain ⟨heA,hlt,y,hy,heq⟩ := mem_filter.mp he
    obtain ⟨hxa,hza⟩ := mem_product.mp heA
    have hyz : y≤z := by omega
    have hzlt := hA z hza
    have hstep : ((z-y : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd (show 0<z-y by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h)
      omega
    have hfield : (x : ZMod p) + (z : ZMod p) = (y : ZMod p) + (y : ZMod p) := by
      exact_mod_cast congrArg (fun n : ℕ => (n : ZMod p)) (show x+z=y+y by omega)
    apply le_trans _ (Nat.mul_le_mul_left S.card (card_shortSteps p d w))
    rw [← card_affine_hits (I := Fin d) (y : ZMod p) ((z-y : ℕ) : ZMod p) hstep S (shortSteps p d w)]
    apply card_le_card
    intro u hu
    obtain ⟨hew,_,b,hb,heB⟩ := mem_filter.mp (mem_filter.mp hu).2
    obtain ⟨hxW,hzW⟩ := mem_product.mp hew
    have hby : b=y := by omega
    subst b
    have hxS : atPoint x u ∈ S := (mem_filter.mp hxW).2
    have hyS : atPoint y u ∈ S := (mem_filter.mp hb).2
    have hzS : atPoint z u ∈ S := (mem_filter.mp hzW).2
    obtain ⟨hxH,_,hxhi⟩ := hS _ hxS
    obtain ⟨hyH,hylo,_⟩ := hS _ hyS
    obtain ⟨hzH,_,hzhi⟩ := hS _ hzS
    have hm i : atPoint x u i + atPoint z u i = atPoint y u i + atPoint y u i := by
      dsimp [atPoint]
      linear_combination u.1 i * hfield
    have hv := step_mem_shortSteps hw hxH hyH hzH hm hylo hxhi hzhi
    refine mem_filter.mpr ⟨mem_univ _, hyS, ?_⟩
    convert hv using 1
    funext i
    simp [atPoint,Nat.cast_sub hyz]
    <;> ring
  obtain ⟨B,hB,hf,h⟩ := extract univ univ_nonempty A W (fun _ _ => filter_subset _ _)
    (S.card*p^d) (S.card*(8*w)^d) point edge
  exact ⟨B,hB,hf,by simpa [ZMod.card] using h⟩

end PRNAffineExtraction

namespace PRNExtraction

open Finset PRNParameters PRNFiniteSampling

def orderedMidpoints (A : Finset ℕ) := (A ×ˢ A).filter fun e => ∃ y ∈ A, e.1+e.2=2*y

/-- A finite three-term progression-free subset with the incidence-dependent loss of
Pohoata and Roche-Newton, Proposition 6.7 (with the logarithmic gain discarded). -/
theorem extraction (A : Finset ℕ) (ha : A.Nonempty) :
    ∃ B ⊆ A, (B : Set ℕ).IsAPOfLengthFree 3 ∧
      ((1:ℝ)/131584) * A.card /
        (2:ℝ)^(2*Real.sqrt (2*Real.logb 2 (max 2 (((orderedMidpoints A).card:ℝ) / A.card)))) ≤ B.card := by
  classical
  let Q := max (2:ℝ) ((orderedMidpoints A).card / (A.card : ℝ))
  let ℓ := level Q
  let d := dimension ℓ
  let k := band ℓ
  obtain ⟨hd,_,hdk,hQ,hround⟩ := rounded_parameters Q (le_max_left _ _)
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max (8*2^k) (A.max' ha + 1))
  letI : Fact p.Prime := ⟨hprime⟩
  have hpk : 8*2^k ≤ p := (le_max_left _ _).trans hp
  have hA (x) (hx : x∈A) : x<p :=
    ((Nat.lt_succ_of_le (A.le_max' x hx)).trans_le ((le_max_right _ _).trans hp))
  let w := p/(8*2^k)
  have hw : 0<w := (PRNShellDensity.floor_radius hpk).1
  obtain ⟨lo,S,hS,hs⟩ := PRNShellDensity.dense_shell_floor (d := d) hd hpk
  obtain ⟨B,hB,hf,hbasic⟩ := PRNAffineExtraction.affine_shell (w := w) hw A hA S hS
  refine ⟨B,hB,hf,?_⟩
  have hshell : p^d ≤ 257*2^(d+2*k)*S.card := hs.trans_eq (by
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
  apply PRNBalance.balance_nat (p := p) (s := S.card) (w := w) (d := d) (k := k) (ℓ := ℓ)
    hprime.pos _ hshell hT hcut hQ hround
  simpa only [two_mul, pow_add, Nat.mul_assoc] using hbasic

end PRNExtraction

#print axioms PRNFiniteSampling.extract
#print axioms PRNIntegerShell.step_mem_shortSteps
#print axioms PRNIntegerShell.card_shortSteps
#print axioms PRNShellDensity.dense_shell_floor
#print axioms PRNParameters.rounded_parameters
#print axioms PRNAffineExtraction.affine_shell
#print axioms PRNExtraction.extraction

namespace PRNExtraction
open Real Finset

/-- The uniform statement in the H2 proposal of reduction PR 43305, blob
346ee169f02e1af77471f47e9d45e92af5ec2ba6. -/
theorem uniform_extraction :
  ∃ c : ℝ, 0 < c ∧ ∀ (A : Finset ℕ), A.Nonempty → ∃ B ⊆ A,
    (B : Set ℕ).IsAPOfLengthFree 3 ∧
    c * (A.card : ℝ) /
      (2 : ℝ) ^ (2 * sqrt (2 * logb 2 (max 2 ((((A ×ˢ A).filter
        (fun (u, v) => ∃ w ∈ A, u + v = 2 * w)).card : ℝ) / A.card)))) ≤ B.card := by
  refine ⟨1/131584, by norm_num, ?_⟩
  intro A hA
  exact extraction A hA

end PRNExtraction

#print axioms PRNExtraction.uniform_extraction
