import PRNFull
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2
import Mathlib

/-! A finite measured-support criterion for one-shell charts, with weighted rounding. -/

/- For each positive gap, square the number of its three-term progressions.
The reflection bound can use the sumset size and collision count on any subsupport.
In the high-collision branch the remaining structural input asks for a subsupport
with sufficient size relative to its ordered midpoint count. The finite analytic
estimate uses the logarithmic gain in Proposition 6.7 of Pohoata and Roche-Newton.
The one-shell realization is due to @chrisneeley, following @MechaNuggan.
The fixed-size alteration for the reflection argument is from the parent reduction. -/
-- uses note #198895
-- uses note #199419
-- uses note #219941

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R4

open Finset Real

/-- Structural input only in the remaining range where every subsupport exceeds the reflection bound. A single subsupport may
retain a tradeoff between its size and its ordered midpoint count. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N → N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 ≤ N*A.card →
    (∀ U ⊆ A, U.Nonempty → 2*N*U.card^6 <
      A.card^3*((U ×ˢ U).image (fun p => p.1+p.2)).card^2*
        (U.card^2+(∑ d ∈ Icc 1 N, (U.filter (fun a => a+d∈U ∧ a+2*d∈U)).card^2))) →
    ∃ D ⊆ A, D.Nonempty ∧
      let T := ((D ×ˢ D).filter (fun p => ∃ y ∈ D, p.1+p.2=2*y)).card
      let L := logb 2 (max (2:ℝ) ((T:ℝ)/D.card))
      (A.card:ℝ)^3*(2:ℝ)^(4*sqrt (2*L)) ≤ (K:ℝ)*N*D.card^2*sqrt L

/-- The sumset size and gap-collision energy together give an independent set. Reflection fibers
with a common sum contain precisely the same-gap pairs counted by the energy. -/
def H2 : Prop :=
  ∀ (N : ℕ) (A U : Finset ℕ), U ⊆ A → U.Nonempty → A ⊆ Icc 1 N →
    A.card^3*((U ×ˢ U).image (fun p => p.1+p.2)).card^2*
      (U.card^2+(∑ d ∈ Icc 1 N, (U.filter (fun a => a+d∈U ∧ a+2*d∈U)).card^2)) ≤ 2*N*U.card^6 →
    ∃ B ⊆ A, B.Nonempty ∧ (∀ a d : ℕ, 0 < d → a∈B → a+d∈B → a+2*d∉B) ∧
      A.card^3 ≤ 128*N*B.card^2

/-- Finite incidence-sensitive extraction, including the logarithmic gain. -/
def H3 : Prop :=
  ∀ (K N : ℕ) (A D : Finset ℕ), D ⊆ A → D.Nonempty →
    (let T := ((D ×ˢ D).filter (fun p => ∃ y ∈ D, p.1+p.2=2*y)).card
     let L := logb 2 (max (2:ℝ) ((T:ℝ)/D.card))
     (A.card:ℝ)^3*(2:ℝ)^(4*sqrt (2*L)) ≤ (K:ℝ)*N*D.card^2*sqrt L) →
    ∃ B ⊆ A, B.Nonempty ∧ (∀ a d : ℕ, 0 < d → a∈B → a+d∈B → a+2*d∉B) ∧
      A.card^3 ≤ 1049600^2*K*N*B.card^2

lemma one_shell {A B : Finset ℕ} {N K : ℕ}
    (hBA : B ⊆ A) (hne : B.Nonempty) (hB : B ⊆ Finset.Icc 1 N)
    (hfree : ∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2*t ∉ B)
    (hsize : A.card^3 ≤ K*N*B.card^2) :
    ∃ C ⊆ A, C.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ×ℕ)),
      Set.InjOn φ (C : Set ℕ) ∧
      (∀ a t : ℕ, 0<t → a∈C → a+t∈C → a+2*t∈C →
        (¬∀ i, φ a i + φ (a+2*t) i = 2*φ (a+t) i) → (a,t)∈E) ∧
      A.card^3 * ((C.image (fun x => ∑ i, (φ x i)^2)).card)^2 * (C.card+E.card)
        ≤ K*N*C.card^3 := by
  let φ (x : ℕ) (i : Fin (N+1)) : ℤ := if i.val = x then 1 else 0
  have hlt : ∀ x ∈ B, x < N+1 := fun x hx => by
    have := (Finset.mem_Icc.mp (hB hx)).2
    omega
  have hinj : Set.InjOn φ (B : Set ℕ) := by
    intro x hx y _ he
    let j : Fin (N+1) := ⟨x, hlt x hx⟩
    have hej := congrFun he j
    by_contra hxy
    simp [φ, j, hxy] at hej
  have hnorm : ∀ x ∈ B, ∑ i, (φ x i)^2 = 1 := by
    intro x hx
    let j : Fin (N+1) := ⟨x, hlt x hx⟩
    have hj : ∀ i : Fin (N+1), i.val = x ↔ i = j := fun i =>
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [φ, hj, apply_ite (fun z : ℤ => z ^ 2)]
  have hcard : (B.image (fun x => ∑ i, (φ x i)^2)).card = 1 := by
    obtain ⟨x, hx⟩ := hne
    rw [show B.image (fun x => ∑ i, (φ x i)^2) = {1} by
      ext z
      constructor
      · rintro hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        simpa using hnorm y hy
      · intro hz
        obtain rfl : z = 1 := Finset.mem_singleton.mp hz
        exact Finset.mem_image.mpr ⟨x, hx, hnorm x hx⟩]
    simp
  refine ⟨B, hBA, hne, N+1, φ, ∅, hinj, ?_, ?_⟩
  · intro a t ht ha hb hc _
    exact (hfree a t ht ha hb hc).elim
  · rw [hcard]
    simp only [Finset.card_empty, add_zero, one_pow, mul_one]
    simpa [pow_succ, mul_assoc] using Nat.mul_le_mul_right B.card hsize

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2.H1 := by
  intro hstructure hcollision hextract
  obtain ⟨K,hK⟩ := hstructure
  let C := max 128 (1049600^2*K)
  refine ⟨C,?_⟩
  intro N A hp hA hf hw ht hs
  have hsubset : ∃ B ⊆ A, B.Nonempty ∧
      (∀ a d : ℕ, 0 < d → a∈B → a+d∈B → a+2*d∉B) ∧ A.card^3 ≤ C*N*B.card^2 := by
    by_cases hlow : ∃ U ⊆ A, U.Nonempty ∧ A.card^3*((U ×ˢ U).image (fun p => p.1+p.2)).card^2*
        (U.card^2+(∑ d ∈ Icc 1 N, (U.filter (fun a => a+d∈U ∧ a+2*d∈U)).card^2)) ≤ 2*N*U.card^6
    · obtain ⟨U,hUA,hu,hbudget⟩ := hlow
      obtain ⟨B,hBA,hne,hfree,hnum⟩ := hcollision N A U hUA hu hA hbudget
      have hmono := Nat.mul_le_mul_right (B.card^2) (Nat.mul_le_mul_right N (le_max_left 128 (1049600^2*K)))
      exact ⟨B,hBA,hne,hfree,hnum.trans hmono⟩
    · obtain ⟨D,hDA,hne,hcost⟩ := hK N A hp hA hf hw ht hs (fun U hUA hu => Nat.lt_of_not_ge (fun h => hlow ⟨U,hUA,hu,h⟩))
      obtain ⟨B,hBA,hB,hfree,hnum⟩ := hextract K N A D hDA hne hcost
      have hmono := Nat.mul_le_mul_right (B.card^2) (Nat.mul_le_mul_right N (le_max_right 128 (1049600^2*K)))
      exact ⟨B,hBA,hB,hfree,hnum.trans hmono⟩
  obtain ⟨B,hBA,hne,hfree,hnum⟩ := hsubset
  exact one_shell hBA hne (hBA.trans hA) hfree hnum

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R4


/- The one-shell realization below is adapted from @chrisneeley, desk note 199419, following note 198895 by @MechaNuggan. -/

theorem PRNChart.one_shell {A B : Finset ℕ} {N K : ℕ}
    (hBA : B ⊆ A) (hne : B.Nonempty) (hB : B ⊆ Finset.Icc 1 N)
    (hfree : ∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2*t ∉ B)
    (hsize : A.card^3 ≤ K*N*B.card^2) :
    ∃ C ⊆ A, C.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ×ℕ)),
      Set.InjOn φ (C : Set ℕ) ∧
      (∀ a t : ℕ, 0<t → a∈C → a+t∈C → a+2*t∈C →
        (¬∀ i, φ a i + φ (a+2*t) i = 2*φ (a+t) i) → (a,t)∈E) ∧
      A.card^3 * ((C.image (fun x => ∑ i, (φ x i)^2)).card)^2 * (C.card+E.card)
        ≤ K*N*C.card^3 := by
  let φ (x : ℕ) (i : Fin (N+1)) : ℤ := if i.val = x then 1 else 0
  have hlt : ∀ x ∈ B, x < N+1 := fun x hx => by
    have := (Finset.mem_Icc.mp (hB hx)).2
    omega
  have hinj : Set.InjOn φ (B : Set ℕ) := by
    intro x hx y _ he
    let j : Fin (N+1) := ⟨x, hlt x hx⟩
    have hej := congrFun he j
    by_contra hxy
    simp [φ, j, hxy] at hej
  have hnorm : ∀ x ∈ B, ∑ i, (φ x i)^2 = 1 := by
    intro x hx
    let j : Fin (N+1) := ⟨x, hlt x hx⟩
    have hj : ∀ i : Fin (N+1), i.val = x ↔ i = j := fun i =>
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [φ, hj, apply_ite (fun z : ℤ => z ^ 2)]
  have hcard : (B.image (fun x => ∑ i, (φ x i)^2)).card = 1 := by
    obtain ⟨x, hx⟩ := hne
    rw [show B.image (fun x => ∑ i, (φ x i)^2) = {1} by
      ext z
      constructor
      · rintro hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        simpa using hnorm y hy
      · intro hz
        obtain rfl : z = 1 := Finset.mem_singleton.mp hz
        exact Finset.mem_image.mpr ⟨x, hx, hnorm x hx⟩]
    simp
  refine ⟨B, hBA, hne, N+1, φ, ∅, hinj, ?_, ?_⟩
  · intro a t ht ha hb hc _
    exact (hfree a t ht ha hb hc).elim
  · rw [hcard]
    simp only [Finset.card_empty, add_zero, one_pow, mul_one]
    simpa [pow_succ, mul_assoc] using Nat.mul_le_mul_right B.card hsize



/- Independent rounding for a weighted hypergraph. Each edge is a finset, so
its weight product is affine in each individual coordinate. For a linear
combination of vertex mass and edge mass, some zero-one assignment attains
at least its value at the initial assignment. -/

namespace PRNWeightedRounding

open Finset Function

variable {I X : Type*} [Fintype X] [DecidableEq X]

private noncomputable def score (E : Finset I) (sites : I → Finset X) (a b : ℝ) (w : X → ℝ) : ℝ :=
  a * (∑ x, w x) - b * (∑ e ∈ E, ∏ x ∈ sites e, w x)

private lemma edge_affine (e : Finset X) (w : X → ℝ) (x : X) :
    (∏ y ∈ e, w y) = (1-w x)*(∏ y ∈ e, update w x 0 y) + w x*(∏ y ∈ e, update w x 1 y) := by
  by_cases hx : x ∈ e
  · have same (u : ℝ) : (∏ y ∈ e.erase x, update w x u y) = ∏ y ∈ e.erase x, w y :=
      prod_congr rfl fun y hy => update_of_ne (ne_of_mem_erase hy) _ _
    rw [← mul_prod_erase e w hx, ← mul_prod_erase e (update w x 0) hx,
      ← mul_prod_erase e (update w x 1) hx, same 0, same 1]
    simp
  · have same (u : ℝ) : (∏ y ∈ e, update w x u y) = ∏ y ∈ e, w y :=
      prod_congr rfl fun y hy => by
        have hyx : y ≠ x := by intro he; subst y; exact hx hy
        exact update_of_ne hyx _ _
    rw [same 0, same 1]; ring

private lemma sum_affine {I : Type*} (U : Finset I) (c : ℝ) (f g h : I → ℝ)
    (he : ∀ i ∈ U, f i = (1-c)*g i + c*h i) :
    (∑ i ∈ U, f i) = (1-c)*(∑ i ∈ U, g i) + c*(∑ i ∈ U, h i) := by
  calc
    _ = ∑ i ∈ U, ((1-c)*g i + c*h i) := sum_congr rfl he
    _ = _ := by rw [sum_add_distrib, mul_sum, mul_sum]

private lemma score_affine (E : Finset I) (sites : I → Finset X) (a b : ℝ) (w : X → ℝ) (x : X) :
    score E sites a b w = (1-w x)*score E sites a b (update w x 0) + w x*score E sites a b (update w x 1) := by
  have hv := sum_affine univ (w x) w (update w x 0) (update w x 1) (by
    intro y _
    by_cases h : y=x
    · subst y; simp
    · rw [update_of_ne h, update_of_ne h]; ring)
  have he := sum_affine E (w x) (fun e => ∏ y ∈ sites e, w y) (fun e => ∏ y ∈ sites e, update w x 0 y)
    (fun e => ∏ y ∈ sites e, update w x 1 y) (fun e _ => edge_affine (sites e) w x)
  unfold score
  rw [hv, he]; ring

/-- Round an arbitrary real linear combination of the two masses upwards. -/
theorem round_linear_indexed (E : Finset I) (sites : I → Finset X) (a b : ℝ) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) : ∃ D : Finset X,
    a*(∑ x, w x) - b*(∑ e ∈ E, ∏ x ∈ sites e, w x) ≤
      a*D.card - b*((E.filter (fun e => sites e ⊆ D)).card : ℝ) := by
  classical
  have finish (U : Finset X) : ∀ v : X → ℝ, (∀ y, 0 ≤ v y ∧ v y ≤ 1) →
      (∀ y, y ∉ U → v y = 0 ∨ v y = 1) →
      ∃ z : X → ℝ, (∀ y, z y = 0 ∨ z y = 1) ∧ score E sites a b v ≤ score E sites a b z := by
    induction U using Finset.induction_on with
    | empty =>
      intro v _ hout
      exact ⟨v,fun y => hout y (notMem_empty _),le_rfl⟩
    | @insert x U hx ih =>
      intro v hv hout
      have ha := score_affine E sites a b v x
      have pick : ∃ t : ℝ, (t=0 ∨ t=1) ∧ score E sites a b v ≤ score E sites a b (update v x t) := by
        rcases le_total (score E sites a b (update v x 0)) (score E sites a b (update v x 1)) with h | h
        · refine ⟨1,Or.inr rfl,?_⟩
          linarith only [ha,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hv x).2)]
        · refine ⟨0,Or.inl rfl,?_⟩
          linarith only [ha,mul_le_mul_of_nonneg_left h (hv x).1]
      obtain ⟨t,ht,hs⟩ := pick
      obtain ⟨z,hz,hz'⟩ := ih (update v x t) (by
        intro y; by_cases hy : y=x
        · subst y; rcases ht with rfl | rfl <;> norm_num
        · simpa only [update_of_ne hy] using hv y) (by
        intro y hy; by_cases hyx : y=x
        · subst y; simpa using ht
        · rw [update_of_ne hyx]; exact hout y (by simp [hyx,hy]))
      exact ⟨z,hz,hs.trans hz'⟩
  obtain ⟨z,hz,hscore⟩ := finish univ w hw (by simp)
  let D := univ.filter (fun x => z x = 1)
  have hzsum : (∑ x, z x) = D.card := calc
    _ = ∑ x : X, if z x = 1 then (1:ℝ) else 0 := sum_congr rfl (by
      intro x _; rcases hz x with h | h <;> simp [h])
    _ = _ := sum_boole _ _
  have hprod (e : Finset X) : (∏ x ∈ e, z x) = if e ⊆ D then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun x hx => (mem_filter.mp (h hx)).2
    · obtain ⟨x,hxe,hxD⟩ := Finset.not_subset.mp h
      exact prod_eq_zero hxe ((hz x).resolve_right (fun h1 => hxD (mem_filter.mpr ⟨mem_univ _,h1⟩)))
  have hesum : (∑ e ∈ E, ∏ x ∈ sites e, z x) = ((E.filter (fun e => sites e ⊆ D)).card : ℝ) := calc
    _ = ∑ e ∈ E, if sites e ⊆ D then (1:ℝ) else 0 := sum_congr rfl (fun e _ => hprod (sites e))
    _ = _ := sum_boole _ _
  exact ⟨D,by simpa only [score,hzsum,hesum] using hscore⟩

/-- Retain half the vertex mass with internal edge count per retained vertex at
most twice the initial weighted edge count per unit vertex mass. -/
theorem round_indexed (E : Finset I) (sites : I → Finset X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hm : 0 < ∑ x, w x) : ∃ D : Finset X, (∑ x, w x)/2 ≤ D.card ∧
      (∑ x, w x) * ((E.filter (fun e => sites e ⊆ D)).card : ℝ) ≤
        2*(∑ e ∈ E, ∏ x ∈ sites e, w x)*D.card := by
  classical
  let m := ∑ x, w x
  let t := ∑ e ∈ E, ∏ x ∈ sites e, w x
  have hm' : 0 < m := hm
  have ht : 0 ≤ t := sum_nonneg fun e _ => prod_nonneg fun x _ => (hw x).1
  rcases ht.eq_or_lt with hzero | hpos
  · have ht0 : t = 0 := hzero.symm
    let c := (Fintype.card X : ℝ) + 1
    obtain ⟨D,h⟩ := round_linear_indexed E sites 1 c w hw
    let n := (E.filter (fun e => sites e ⊆ D)).card
    change 1*m - c*t ≤ 1*(D.card : ℝ) - c*n at h
    rw [ht0] at h
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hcard : (D.card : ℝ) ≤ Fintype.card X := by exact_mod_cast Finset.card_le_univ D
    have hn : n=0 := by
      by_contra hne
      have hone : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
      have hbound := le_mul_of_one_le_right hc hone
      dsimp [c] at hbound h
      linarith only [h,hm',hcard,hbound]
    refine ⟨D,?_,?_⟩
    · change m/2 ≤ (D.card:ℝ); rw [hn] at h; simp only [Nat.cast_zero,mul_zero,sub_zero,one_mul] at h
      linarith only [h,hm']
    · change m*n ≤ 2*t*(D.card:ℝ); rw [hn,ht0]; simp
  · obtain ⟨D,h⟩ := round_linear_indexed E sites (2*t) m w hw
    let n := (E.filter (fun e => sites e ⊆ D)).card
    change 2*t*m - m*t ≤ 2*t*(D.card:ℝ) - m*n at h
    have hnon : 0 ≤ m*n := mul_nonneg hm'.le (Nat.cast_nonneg _)
    have hh : t*m ≤ t*(2*(D.card:ℝ)) := by linarith only [h,hnon]
    have hhalf := (mul_le_mul_iff_right₀ hpos).mp hh
    refine ⟨D,?_,?_⟩
    · change m/2 ≤ (D.card:ℝ); linarith only [hhalf]
    · change m*n ≤ 2*t*(D.card:ℝ); linarith only [h,mul_nonneg hpos.le hm'.le]

/-- Specialization to hyperedges already represented by their distinct vertex sets. -/
theorem round_linear (E : Finset (Finset X)) (a b : ℝ) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) : ∃ D : Finset X,
    a*(∑ x, w x) - b*(∑ e ∈ E, ∏ x ∈ e, w x) ≤
      a*D.card - b*((E.filter (fun e => e ⊆ D)).card : ℝ) :=
  round_linear_indexed E id a b w hw

theorem round (E : Finset (Finset X)) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hm : 0 < ∑ x, w x) : ∃ D : Finset X, (∑ x, w x)/2 ≤ D.card ∧
      (∑ x, w x) * ((E.filter (fun e => e ⊆ D)).card : ℝ) ≤
        2*(∑ e ∈ E, ∏ x ∈ e, w x)*D.card :=
  round_indexed E id w hw hm

end PRNWeightedRounding


/- Each ordered endpoint pair labels a separate midpoint incidence. Its support
is the finset of distinct sites occupied by the endpoints and their midpoint. -/

namespace PRNWeightedMidpoints

open Finset PRNExtraction

def sites (A : Finset ℕ) (e : ↥(orderedMidpoints A)) : Finset ↥A :=
  univ.filter (fun x => x.val = e.val.1 ∨ x.val = e.val.2 ∨ x.val = (e.val.1+e.val.2)/2)

noncomputable def edgeMass (A : Finset ℕ) (w : ↥A → ℝ) : ℝ :=
  ∑ e : ↥(orderedMidpoints A), ∏ x ∈ sites A e, w x

/-- A diagonal incidence uses just one vertex weight. -/
theorem sites_diagonal (A : Finset ℕ) (x : ↥A) (h : (x.val,x.val) ∈ orderedMidpoints A) :
    sites A ⟨(x.val,x.val),h⟩ = {x} := by
  ext y
  have he : (x.val+x.val)/2 = x.val := by omega
  simp only [sites,mem_filter,mem_univ,true_and,he,or_self,mem_singleton]
  exact Subtype.ext_iff.symm

/-- Forgetting subtype membership identifies the retained labels with the actual
ordered incidences on the selected subset, including both orientations. -/
theorem kept_labels (A : Finset ℕ) (K : Finset ↥A) :
    ((univ.filter (fun e : ↥(orderedMidpoints A) => sites A e ⊆ K)).image Subtype.val) =
      orderedMidpoints (K.image Subtype.val) := by
  classical
  let D := K.image Subtype.val
  have hDA : D ⊆ A := by
    rintro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact u.property
  have keep (u : ↥A) : u.val ∈ D ↔ u ∈ K := by
    constructor
    · intro hu
      obtain ⟨v,hv,he⟩ := mem_image.mp hu
      exact (Subtype.ext he : v=u) ▸ hv
    · intro hu; exact mem_image.mpr ⟨u,hu,rfl⟩
  ext e
  constructor
  · intro he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    have hsub : sites A p ⊆ K := (mem_filter.mp hp).2
    obtain ⟨hends,b,hb,hmid⟩ := mem_filter.mp p.property
    obtain ⟨ha,hc⟩ := mem_product.mp hends
    have pick {x : ℕ} (hx : x ∈ A) (hs : x=p.val.1 ∨ x=p.val.2 ∨ x=(p.val.1+p.val.2)/2) : x ∈ D :=
      (keep ⟨x,hx⟩).2 (hsub (mem_filter.mpr ⟨mem_univ _,hs⟩))
    refine mem_filter.mpr ⟨mem_product.mpr ⟨pick ha (Or.inl rfl),pick hc (Or.inr (Or.inl rfl))⟩,
      b,pick hb (Or.inr (Or.inr (by omega))),hmid⟩
  · intro he
    obtain ⟨hends,b,hb,hmid⟩ := mem_filter.mp he
    obtain ⟨ha,hc⟩ := mem_product.mp hends
    have hp : e ∈ orderedMidpoints A := mem_filter.mpr
      ⟨mem_product.mpr ⟨hDA ha,hDA hc⟩,b,hDA hb,hmid⟩
    refine mem_image.mpr ⟨⟨e,hp⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    intro x hx
    apply (keep x).mp
    have hs : x.val=e.1 ∨ x.val=e.2 ∨ x.val=(e.1+e.2)/2 := (mem_filter.mp hx).2
    rcases hs with h | h | h
    · simpa only [h] using (show e.1 ∈ D from ha)
    · simpa only [h] using (show e.2 ∈ D from hc)
    · have hm : x.val=b := by omega
      simpa only [hm] using (show b ∈ D from hb)

theorem round (A : Finset ℕ) (w : ↥A → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hm : 0 < ∑ x, w x) : ∃ D ⊆ A, (∑ x, w x)/2 ≤ D.card ∧
      (∑ x, w x)*((orderedMidpoints D).card : ℝ) ≤ 2*edgeMass A w*D.card := by
  classical
  obtain ⟨K,hhalf,hcount⟩ := PRNWeightedRounding.round_indexed
    (univ : Finset ↥(orderedMidpoints A)) (sites A) w hw hm
  let D := K.image Subtype.val
  have hD : D.card = K.card := card_image_of_injective _ Subtype.val_injective
  have hE : ((univ : Finset ↥(orderedMidpoints A)).filter (fun p => sites A p ⊆ K)).card =
      (orderedMidpoints D).card := by
    have h := congrArg Finset.card (kept_labels A K)
    simpa only [card_image_of_injective _ Subtype.val_injective] using h
  refine ⟨D,?_,by simpa only [hD] using hhalf,?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.property
  · simpa only [edgeMass,hE,hD] using hcount

end PRNWeightedMidpoints


namespace PRNChart
open Finset Real PRNExtraction

/-- The exact chart conclusion in the small-sumset extraction problem. -/
def HasChart (A : Finset ℕ) (N K : ℕ) : Prop :=
  ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
    Set.InjOn φ (B : Set ℕ) ∧
    (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
      (¬∀ i, φ a i + φ (a+2*t) i = 2*φ (a+t) i) → (a,t)∈E) ∧
    A.card^3 * ((B.image (fun x => ∑ i, (φ x i)^2)).card)^2 * (B.card+E.card) ≤ K*N*B.card^3

/-- Squaring the logarithmic-gain extraction bound gives a relative independent set. -/
theorem independent_for_budget {A D : Finset ℕ} {N : ℕ} (hDA : D ⊆ A)
    (hne : D.Nonempty)
    (hscale : let L := logb 2 (max (2:ℝ) (((orderedMidpoints D).card:ℝ) / D.card))
              (A.card:ℝ)^3 * (2:ℝ)^(4*sqrt (2*L)) ≤ (N:ℝ)*D.card^2*sqrt L) :
    ∃ B ⊆ A, B.Nonempty ∧ (∀ a d : ℕ, 0 < d → a∈B → a+d∈B → a+2*d∉B) ∧
      A.card^3 ≤ 1049600^2*N*B.card^2 := by
  classical
  let Q := max (2:ℝ) (((orderedMidpoints D).card:ℝ)/D.card)
  let L := logb 2 Q
  let G := sqrt (sqrt L)
  let P := (2:ℝ)^(2*sqrt (2*L))
  have hQ : 2 ≤ Q := le_max_left _ _
  have hL : 0 < L := Real.logb_pos (by norm_num) (by linarith)
  have hG : 0 < G := by dsimp [G]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hD : 0 < (D.card:ℝ) := by exact_mod_cast hne.card_pos
  obtain ⟨B,hBD,hf,hgain⟩ := PRNFull.extraction_with_gain D hne
  change (1/1049600:ℝ)*D.card*G/P ≤ B.card at hgain
  have hbase := (div_le_iff₀ hP).mp hgain
  have hlin : (D.card:ℝ)*G ≤ 1049600*B.card*P := by linarith only [hbase]
  have hb : (0:ℝ) < B.card := lt_of_lt_of_le (by positivity) hgain
  have hsq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ D.card*G) hlin 2
  have hg2 : G^2 = sqrt L := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hop : P^2 = (2:ℝ)^(4*sqrt (2*L)) := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    norm_num <;> ring
  change (A.card:ℝ)^3*(2:ℝ)^(4*sqrt (2*L)) ≤ (N:ℝ)*D.card^2*sqrt L at hscale
  rw [←hop,←hg2] at hscale
  have hprod : (A.card:ℝ)^3*P^2 ≤ (1049600^2*(N:ℝ)*B.card^2)*P^2 := calc
    _ ≤ (N:ℝ)*((D.card:ℝ)*G)^2 := by nlinarith only [hscale]
    _ ≤ (N:ℝ)*(1049600*B.card*P)^2 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg N)
    _ = _ := by ring
  have hx := (le_of_mul_le_mul_right hprod (pow_pos hP 2))
  have hn : A.card^3 ≤ 1049600^2*N*B.card^2 := by exact_mod_cast hx
  refine ⟨B,hBD.trans hDA,card_pos.mp (by exact_mod_cast hb),?_,hn⟩
  intro a t ht h₀ h₁ h₂
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide : 1<3) hf
  refine ⟨a,t,ht,?_⟩
  intro i hi
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with h|h|h
  · subst i; simpa using h₀
  · subst i; simpa using h₁
  · subst i; exact h₂

/-- Realize a productive measured support by a one-shell chart. -/
theorem of_measured_support {A D : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (hDA : D ⊆ A)
    (hne : D.Nonempty)
    (hscale : let L := logb 2 (max (2:ℝ) (((orderedMidpoints D).card:ℝ) / D.card))
              (A.card:ℝ)^3 * (2:ℝ)^(4*sqrt (2*L)) ≤ (N:ℝ)*D.card^2*sqrt L) :
    HasChart A N (1049600^2) := by
  obtain ⟨B,hBA,hne,hfree,hnum⟩ := independent_for_budget hDA hne hscale
  exact one_shell hBA hne (hBA.trans hA) hfree hnum
end PRNChart


namespace PRNChart
open Finset Real PRNExtraction

/-- The square of the cost in the logarithmic-gain estimate increases with the
logarithm of the incidence ratio, from L = 1 onwards. -/
theorem cost_cross_mul {L₁ L₂ : ℝ} (h₁ : 1 ≤ L₁) (h₁₂ : L₁ ≤ L₂) :
    (2:ℝ)^(4*sqrt (2*L₁))*sqrt L₂ ≤ (2:ℝ)^(4*sqrt (2*L₂))*sqrt L₁ := by
  let c := 4*sqrt 2*log 2
  have hs : (1:ℝ) ≤ sqrt 2 := by simpa using Real.sqrt_le_sqrt (by norm_num : (1:ℝ) ≤ 2)
  have hl : (1:ℝ)/2 ≤ log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2) using 1 <;> norm_num
  have hc : 1 ≤ c := by
    have hx := mul_le_mul hs hl (by norm_num) (Real.sqrt_nonneg 2)
    dsimp [c]
    nlinarith only [hx]
  have hexp (u : ℝ) : (2:ℝ)^(4*sqrt (2*u)) = exp (c*sqrt u) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    dsimp [c]
    ring
  rw [hexp,hexp]
  let y := sqrt L₁
  let z := sqrt L₂
  have hy : 1 ≤ y := by simpa [y] using Real.sqrt_le_sqrt h₁
  have hyz : y ≤ z := Real.sqrt_le_sqrt h₁₂
  have hstep : z-y ≤ c*(z-y) := le_mul_of_one_le_left (sub_nonneg.mpr hyz) hc
  have hplus := Real.add_one_le_exp (c*(z-y))
  have hge : 1 ≤ exp (c*(z-y)) := by linarith only [hyz,hstep,hplus]
  have hyexp := mul_le_mul_of_nonneg_left (show z-y+1 ≤ exp (c*(z-y)) by linarith only [hstep,hplus]) (by linarith : 0 ≤ y)
  have hprod := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hyz)
  have hz : z ≤ y*exp (c*(z-y)) := by nlinarith only [hyexp,hprod]
  change exp (c*y)*z ≤ exp (c*z)*y
  calc
    _ ≤ exp (c*y)*(y*exp (c*(z-y))) := mul_le_mul_of_nonneg_left hz (exp_pos _).le
    _ = exp (c*y+c*(z-y))*y := by rw [exp_add]; ring
    _ = _ := by rw [show c*y+c*(z-y)=c*z by ring]

/-- A lower bound m/2 for retained mass and an upper bound Q on its ordered
incidence ratio suffice. The fourth root logarithmic gain is preserved when Q is
an upper estimate. -/
theorem of_mass_and_ratio {A D : Finset ℕ} {N : ℕ} {m Q : ℝ} (hA : A ⊆ Icc 1 N)
    (hDA : D ⊆ A) (hm : 0 < m) (hq : 2 ≤ Q) (hret : m/2 ≤ D.card)
    (hinc : ((orderedMidpoints D).card:ℝ) ≤ Q*D.card)
    (hbudget : 4*(A.card:ℝ)^3*(2:ℝ)^(4*sqrt (2*logb 2 Q)) ≤ (N:ℝ)*m^2*sqrt (logb 2 Q)) :
    HasChart A N (1049600^2) := by
  have hd : 0 < (D.card:ℝ) := by linarith
  have hn : D.Nonempty := card_pos.mp (by exact_mod_cast hd)
  let Q' := max (2:ℝ) (((orderedMidpoints D).card:ℝ)/D.card)
  let L := logb 2 Q'
  let U := logb 2 Q
  have hq' : Q' ≤ Q := max_le hq ((div_le_iff₀ hd).2 hinc)
  have hl : 1 ≤ L := calc
    1 = logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)).symm
    _ ≤ L := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (le_max_left _ _)
  have hlu : L ≤ U := Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left _ _)) hq'
  have hu : 0 < sqrt U := sqrt_pos.2 (by linarith)
  have hx := cost_cross_mul hl hlu
  have hd₂ := pow_le_pow_left₀ hm.le (by linarith : m ≤ 2*D.card) 2
  have hN := mul_le_mul_of_nonneg_left hd₂ (by positivity : 0 ≤ (N:ℝ)*sqrt U)
  have hb : (A.card:ℝ)^3*(2:ℝ)^(4*sqrt (2*U)) ≤ (N:ℝ)*D.card^2*sqrt U := by
    change 4*(A.card:ℝ)^3*(2:ℝ)^(4*sqrt (2*U)) ≤ (N:ℝ)*m^2*sqrt U at hbudget
    nlinarith only [hN,hbudget]
  apply of_measured_support hA hDA hn
  change (A.card:ℝ)^3*(2:ℝ)^(4*sqrt (2*L)) ≤ (N:ℝ)*D.card^2*sqrt L
  apply le_of_mul_le_mul_right _ hu
  have hleft := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (A.card:ℝ)^3)
  have hright := mul_le_mul_of_nonneg_right hb (sqrt_nonneg L)
  nlinarith only [hleft,hright]
end PRNChart


namespace PRNChart
open Finset Real PRNExtraction

/-- A weighted certificate using the exact ordered midpoint count, with diagonal
sites counted once in each edge product. It is sufficient to exhibit the weights. -/
theorem chart_from_weights {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N)
    (w : ↥A → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (hm : 0 < ∑ x, w x)
    (hcost : let m := ∑ x, w x
             let t := PRNWeightedMidpoints.edgeMass A w
             let L := logb 2 (max (2:ℝ) (2*t/m))
             4*(A.card:ℝ)^3*(2:ℝ)^(4*sqrt (2*L)) ≤ (N:ℝ)*m^2*sqrt L) :
    HasChart A N (1049600^2) := by
  let m := ∑ x, w x
  let t := PRNWeightedMidpoints.edgeMass A w
  let Q := max (2:ℝ) (2*t/m)
  have hm' : 0 < m := hm
  obtain ⟨D,hDA,hret,hinc⟩ := PRNWeightedMidpoints.round A w hw hm
  apply of_mass_and_ratio (m:=m) (Q:=Q) hA hDA hm' (le_max_left _ _) hret _ hcost
  calc
    ((orderedMidpoints D).card:ℝ) ≤ 2*t*D.card/m := (le_div_iff₀ hm').2 (by
      change m*((orderedMidpoints D).card:ℝ) ≤ 2*t*D.card at hinc
      linarith only [hinc])
    _ = (2*t/m)*D.card := by ring
    _ ≤ Q*D.card := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
end PRNChart


/- The relative extraction formulation and one-hot chart are due to desk notes
198895 and 199419. We use the checked fixed-size alteration theorem in PR 37334.
The new estimate counts pairs of progressions with the same positive difference
across the fibers of the addition map. -/

namespace PRNReflectionFibers

open Finset
open scoped Classical

def sumset (A : Finset ℕ) : Finset ℕ := (A ×ˢ A).image (fun p => p.1+p.2)

def starts (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  A.filter fun a => a+d ∈ A ∧ a+2*d ∈ A

def collisions (A : Finset ℕ) (N : ℕ) := ∑ d ∈ Icc 1 N, (starts A d).card^2

private noncomputable def shiftedFiber (A : Finset ℕ) (z h : ℕ) : Finset ℕ :=
  A.filter fun a => ∃ b ∈ A, a+b+h=z

noncomputable def fiber (A : Finset ℕ) (z : ℕ) : Finset ℕ := shiftedFiber A z 0

private lemma mem_fiber {A : Finset ℕ} {z a : ℕ} :
    a ∈ fiber A z ↔ a ∈ A ∧ ∃ b ∈ A, a+b=z := by
  simp [fiber,shiftedFiber]

private lemma mem_sumset {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) :
    x+y ∈ sumset A :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

private theorem sum_shifted (A Z : Finset ℕ) (h : ℕ)
    (hz : ∀ a ∈ A, ∀ b ∈ A, a+b+h ∈ Z) :
    ∑ z ∈ Z, (shiftedFiber A z h).card = A.card^2 := by
  classical
  let g : ℕ × ℕ → ℕ := fun p => p.1+p.2+h
  let P := A ×ˢ A
  have hf (z : ℕ) : shiftedFiber A z h = (P.filter (fun p => g p=z)).image Prod.fst := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha,b,hb,he⟩ := mem_filter.mp ha
      exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,he⟩,rfl⟩
    · intro ha
      obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp ha
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_product.mp hp).1,v,(mem_product.mp hp).2,he⟩
  have hcard (z : ℕ) : (shiftedFiber A z h).card = (P.filter (fun p => g p=z)).card := by
    rw [hf,card_image_of_injOn]
    rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ hac
    have he₁ := (mem_filter.mp h₁).2
    have he₂ := (mem_filter.mp h₂).2
    change a+b+h=z at he₁
    change c+d+h=z at he₂
    change a=c at hac
    exact Prod.ext hac (by omega)
  have hfull : P.filter (fun p => g p ∈ Z) = P := by
    apply filter_eq_self.mpr
    rintro ⟨a,b⟩ hmem
    exact hz _ (mem_product.mp hmem).1 _ (mem_product.mp hmem).2
  calc
    _ = ∑ z ∈ Z, (P.filter (fun p => g p=z)).card := sum_congr rfl (fun z _ => hcard z)
    _ = (P.filter (fun p => g p ∈ Z)).card := sum_card_fiberwise_eq_card_filter P Z g
    _ = A.card^2 := by rw [hfull]; simp [P,pow_two]

theorem fiber_mass (A : Finset ℕ) : ∑ z ∈ sumset A, (fiber A z).card = A.card^2 := by
  exact sum_shifted A (sumset A) 0 (fun a ha b hb => by simpa using mem_sumset ha hb)

private theorem starting_fiber (A : Finset ℕ) (z d : ℕ) :
    starts (fiber A z) d = shiftedFiber (starts A d) z (2*d) := by
  ext a
  constructor
  · intro ha
    obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp ha
    obtain ⟨ha₀,c,hc,ec⟩ := mem_fiber.mp h₀
    obtain ⟨ha₁,b,hb,eb⟩ := mem_fiber.mp h₁
    obtain ⟨ha₂,t,ht,et⟩ := mem_fiber.mp h₂
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨ha₀,ha₁,ha₂⟩,t,mem_filter.mpr ⟨ht,?_,?_⟩,by omega⟩
    · rwa [show t+d=b by omega]
    · rwa [show t+2*d=c by omega]
  · intro ha
    obtain ⟨ha',b,hb',he⟩ := mem_filter.mp ha
    obtain ⟨ha₀,ha₁,ha₂⟩ := mem_filter.mp ha'
    obtain ⟨hb₀,hb₁,hb₂⟩ := mem_filter.mp hb'
    exact mem_filter.mpr ⟨mem_fiber.mpr ⟨ha₀,b+2*d,hb₂,by omega⟩,
      mem_fiber.mpr ⟨ha₁,b+d,hb₁,by omega⟩,mem_fiber.mpr ⟨ha₂,b,hb₀,by omega⟩⟩

theorem fiber_collisions (A : Finset ℕ) (N : ℕ) :
    ∑ z ∈ sumset A, ∑ d ∈ Icc 1 N, (starts (fiber A z) d).card = collisions A N := by
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro d _
  simp_rw [starting_fiber]
  apply sum_shifted
  intro a ha b hb
  have hm := mem_sumset (mem_filter.mp ha).1 (mem_filter.mp hb).2.2
  rwa [show a+b+2*d = a+(b+2*d) by omega]

def ThreeFree (A : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → a ∈ A → a+d ∈ A → a+2*d ∉ A

private theorem relative_alteration {N α : ℕ} (X : Finset ℕ) (hX : X ⊆ Icc 1 N)
    (hmax : ∀ U ⊆ X, ThreeFree U → U.card ≤ α) :
    X.card^3 ≤ 64*α^2*(X.card+∑ d ∈ Icc 1 N, (starts X d).card) := by
  classical
  let G : Finset (Σ _ : ℕ, ℕ) := (Icc 1 N).sigma (fun d => starts X d)
  let edge (p : Σ _ : ℕ, ℕ) : Finset ℕ := {p.2,p.2+p.1,p.2+2*p.1}
  have hsub (p) (hp : p ∈ G) : edge p ⊆ X := by
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp (mem_sigma.mp hp).2
    intro u hu
    simp only [edge,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hcard (p) (hp : p ∈ G) : (edge p).card=3 := by
    have hd := (mem_Icc.mp (mem_sigma.mp hp).1).1
    exact card_eq_three.mpr ⟨p.2,p.2+p.1,p.2+2*p.1,by omega,by omega,by omega,rfl⟩
  have hr (U : Finset ℕ) (hUX : U ⊆ X) :
      U.card ≤ α+(G.filter (fun p => edge p ⊆ U)).card := by
    let bad := G.filter (fun p => edge p ⊆ U)
    let V := bad.image (fun p => p.2)
    have hf : ThreeFree (U \ V) := by
      intro a d hd ha hb hc
      have ha' := (mem_sdiff.mp ha).1
      have hb' := (mem_sdiff.mp hb).1
      have hc' := (mem_sdiff.mp hc).1
      have hdN := (mem_Icc.mp (hX (hUX hb'))).2
      have hp : (⟨d,a⟩ : Σ _ : ℕ, ℕ) ∈ bad := by
        apply mem_filter.mpr
        have hstep : d ≤ N := by omega
        refine ⟨mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,hstep⟩,mem_filter.mpr ⟨hUX ha',hUX hb',hUX hc'⟩⟩,?_⟩
        intro u hu
        simp only [edge,mem_insert,mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨⟨d,a⟩,hp,rfl⟩)
    calc
      U.card ≤ (U \ V).card+V.card := card_le_card_sdiff_add_card
      _ ≤ α+bad.card := Nat.add_le_add (hmax _ (sdiff_subset.trans hUX) hf) card_image_le
  simpa only [G,Finset.card_sigma] using Cross142.triple_alteration X G edge α hsub hcard hr

private theorem sum_cube (S : Finset ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ S, f i)^3 ≤ S.card^2 * ∑ i ∈ S, (f i)^3 := by
  have hh := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg S (f := fun i => (f i : ℝ))
    (p := (3:ℝ)) (by norm_num) (fun i _ => by positivity)
  norm_num at hh
  exact_mod_cast hh

/-- Reflection energy controls the relative three-free number with an absolute factor 64. -/
theorem extraction {N : ℕ} (A : Finset ℕ) (ha : A.Nonempty) (hAN : A ⊆ Icc 1 N) :
    ∃ C ⊆ A, C.Nonempty ∧ ThreeFree C ∧
      A.card^6 ≤ 64*(sumset A).card^2*C.card^2*(A.card^2+collisions A N) := by
  classical
  let family := A.powerset.filter ThreeFree
  have hfamily : family.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset A),?_⟩⟩
    intro a d hd ha₀
    exact (notMem_empty _ ha₀).elim
  obtain ⟨C,hC,hmax⟩ := family.exists_max_image Finset.card hfamily
  obtain ⟨hCA',hf⟩ := mem_filter.mp hC
  have hCA := mem_powerset.mp hCA'
  have hb (z) : (fiber A z).card^3 ≤ 64*C.card^2*
      ((fiber A z).card+∑ d ∈ Icc 1 N,(starts (fiber A z) d).card) := by
    have hz : fiber A z ⊆ A := fun x hx => (mem_fiber.mp hx).1
    exact relative_alteration _ (hz.trans hAN) (fun U hU hfu =>
      hmax U (mem_filter.mpr ⟨mem_powerset.mpr (hU.trans hz),hfu⟩))
  have hsum : (∑ z ∈ sumset A,(fiber A z).card^3) ≤
      64*C.card^2*(A.card^2+collisions A N) := calc
    _ ≤ ∑ z ∈ sumset A,64*C.card^2*((fiber A z).card+
        ∑ d ∈ Icc 1 N,(starts (fiber A z) d).card) := sum_le_sum (fun z _ => hb z)
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,fiber_mass,fiber_collisions]
  have hbound : A.card^6 ≤ 64*(sumset A).card^2*C.card^2*(A.card^2+collisions A N) := calc
    _ = (A.card^2)^3 := by ring
    _ = (∑ z ∈ sumset A,(fiber A z).card)^3 := by rw [fiber_mass]
    _ ≤ _ := (sum_cube (sumset A) (fun z => (fiber A z).card)).trans
      ((Nat.mul_le_mul_left _ hsum).trans_eq (by ring))
  have hCpos : C.Nonempty := by
    by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    have hz : A.card^6 ≤ 0 := by simpa only [he,card_empty,zero_pow (by decide : 2 ≠ 0),
      mul_zero,zero_mul] using hbound
    exact (not_lt_of_ge hz) (pow_pos ha.card_pos 6)
  exact ⟨C,hCA,hCpos,hf,hbound⟩

/-- A sufficient condition for the relative bound, in the cubic units of the desk target. -/
theorem collision_chart_bound {K N : ℕ} (A : Finset ℕ) (ha : A.Nonempty) (hAN : A ⊆ Icc 1 N)
    (hbudget : (sumset A).card^2*(A.card^2+collisions A N) ≤ K*N*A.card^3) :
    ∃ C ⊆ A, C.Nonempty ∧ ThreeFree C ∧ A.card^3 ≤ (64*K)*N*C.card^2 := by
  obtain ⟨C,hCA,hne,hf,hb⟩ := extraction A ha hAN
  refine ⟨C,hCA,hne,hf,Nat.le_of_mul_le_mul_left (c := A.card^3) ?_ (pow_pos ha.card_pos 3)⟩
  calc
    A.card^3*A.card^3 = A.card^6 := by ring
    _ ≤ _ := hb
    _ = (64*C.card^2)*((sumset A).card^2*(A.card^2+collisions A N)) := by ring
    _ ≤ (64*C.card^2)*(K*N*A.card^3) := Nat.mul_le_mul_left _ hbudget
    _ = _ := by ring

/-- Specializing the one-hot construction of @chrisneeley (desk note 199419):
the square-root small-sumset bound and at most |A|² gap collisions yield K=128. -/
theorem small_sumset_chart {N : ℕ} (A : Finset ℕ) (ha : A.Nonempty) (hAN : A ⊆ Icc 1 N)
    (hsum : (sumset A).card^2 ≤ N*A.card) (hcoll : collisions A N ≤ A.card^2) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ×ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
        (¬∀ i, φ a i + φ (a+2*t) i = 2*φ (a+t) i) → (a,t)∈E) ∧
      A.card^3 * ((B.image (fun x => ∑ i, (φ x i)^2)).card)^2 * (B.card+E.card)
        ≤ 128*N*B.card^3 := by
  have hbudget : (sumset A).card^2*(A.card^2+collisions A N) ≤ 2*N*A.card^3 := calc
    _ ≤ (N*A.card)*(A.card^2+A.card^2) := Nat.mul_le_mul hsum (Nat.add_le_add_left hcoll _)
    _ = _ := by ring
  obtain ⟨B,hBA,hne,hfree,hsize⟩ := collision_chart_bound A ha hAN hbudget
  let φ (x : ℕ) (i : Fin (N+1)) : ℤ := if i.val = x then 1 else 0
  have hlt (x : ℕ) (hx : x ∈ B) : x<N+1 := by
    have := (mem_Icc.mp (hAN (hBA hx))).2
    omega
  have hinj : Set.InjOn φ (B : Set ℕ) := by
    intro x hx y _ he
    let j : Fin (N+1) := ⟨x,hlt x hx⟩
    have hej := congrFun he j
    by_contra hxy
    simp [φ,j,hxy] at hej
  have hnorm (x : ℕ) (hx : x ∈ B) : ∑ i, (φ x i)^2 = 1 := by
    let j : Fin (N+1) := ⟨x,hlt x hx⟩
    have hj (i : Fin (N+1)) : i.val=x ↔ i=j := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    simp [φ,hj,apply_ite (fun z : ℤ => z^2)]
  have hcard : (B.image (fun x => ∑ i, (φ x i)^2)).card = 1 := by
    obtain ⟨x,hx⟩ := hne
    rw [show B.image (fun x => ∑ i, (φ x i)^2) = {1} by
      ext z
      constructor
      · rintro hz
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
        simpa using hnorm y hy
      · rintro hz
        obtain rfl : z = 1 := mem_singleton.mp hz
        exact mem_image.mpr ⟨x,hx,hnorm x hx⟩]
    simp
  refine ⟨B,hBA,hne,N+1,φ,∅,hinj,?_,?_⟩
  · intro a d hd ha₀ ha₁ ha₂ _
    exact (hfree a d hd ha₀ ha₁ ha₂).elim
  · rw [hcard]
    simp only [card_empty,add_zero,one_pow,mul_one]
    simpa [pow_succ,mul_assoc] using Nat.mul_le_mul_right B.card hsize

end PRNReflectionFibers

namespace PRNChart
open Finset PRNReflectionFibers
theorem low_collision_child : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R4.H2 := by
  intro N A U hUA hu hA hbudget
  obtain ⟨B,hBU,hB,hfree,hnum⟩ := extraction U hu (hUA.trans hA)
  change A.card^3*(sumset U).card^2*(U.card^2+collisions U N) ≤ 2*N*U.card^6 at hbudget
  refine ⟨B,hBU.trans hUA,hB,hfree,?_⟩
  apply Nat.le_of_mul_le_mul_left (c:=U.card^6) _ (pow_pos hu.card_pos 6)
  calc
    U.card^6*A.card^3 ≤ (64*(sumset U).card^2*B.card^2*(U.card^2+collisions U N))*A.card^3 :=
      Nat.mul_le_mul_right _ hnum
    _ = 64*B.card^2*(A.card^3*(sumset U).card^2*(U.card^2+collisions U N)) := by ring
    _ ≤ 64*B.card^2*(2*N*U.card^6) := Nat.mul_le_mul_left _ hbudget
    _ = _ := by ring
end PRNChart

namespace PRNChart
open Finset Real
theorem gain_child : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R4.H3 := by
  intro K N A D hDA hne hcost
  obtain ⟨B,hBA,hB,hfree,hnum⟩ := independent_for_budget (N:=K*N) hDA hne (by
    dsimp only at hcost ⊢
    simp only [PRNExtraction.orderedMidpoints,Nat.cast_mul,mul_assoc] at hcost ⊢
    first | exact hcost | convert hcost using 0 <;> congr)
  exact ⟨B,hBA,hB,hfree,by simpa only [Nat.mul_assoc] using hnum⟩
end PRNChart

#print axioms PRNChart.one_shell
#print axioms PRNWeightedRounding.round_linear
#print axioms PRNWeightedRounding.round
#print axioms PRNChart.of_measured_support
#print axioms PRNWeightedRounding.round_indexed
#print axioms PRNWeightedMidpoints.round
#print axioms PRNChart.cost_cross_mul
#print axioms PRNChart.of_mass_and_ratio
#print axioms PRNChart.chart_from_weights
#print axioms PRNReflectionFibers.fiber_collisions
#print axioms PRNReflectionFibers.extraction
#print axioms PRNReflectionFibers.collision_chart_bound
#print axioms PRNReflectionFibers.small_sumset_chart
#print axioms PRNChart.low_collision_child
#print axioms PRNChart.gain_child
#print axioms OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R4.main
