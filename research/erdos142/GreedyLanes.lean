import GreedyProduct
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# Increasing greedy extraction can fail at every fixed density power

For every integer `p ≥ 2`, multiplicative factor `C`, and starting scale `T`,
`GreedyLanes.all_density_powers` gives `N ≥ T`, a four-term-progression-free
set `S ⊆ {0,…,N−1}`, and its increasing-greedy three-free subset `G` with
`C * |G| * N^(p−1) < |S|^p`. Thus no fixed power of the support density
gives a uniform lower bound for the density selected by this algorithm.
The final theorem, `all_real_density_powers`, gives the normalized inequality
`C*(|G|/N) < (|S|/N)^p` for every real `p ≥ 0`, every `C > 0`, and arbitrarily
large `N`, using the interval `{1,…,N}` of the original problem.

Start with a three-free set `A ⊆ {0,…,L−1}` of size `n`. Two separated
intervals each hold `n` points; greedy accepts all of them. Each of their
`n²` distinct pairwise progression completions lies in a third interval and
is rejected. The third interval is itself three-free, so it supplies a witness
of size `n²`. No four-term progression can cross the three intervals.
The total ambient length is at most `27*L²`. Mathlib's finite Behrend
sphere bound supplies sufficiently large `A` for any prescribed power.

This result concerns the increasing scan suggested in project notes 195318
and 195327. Related three-interval arguments appear in notes 185911 and
196515. The comparison for exact four-free maximizers remains open.
Compile `DenseGreedy.lean` and `GreedyProduct.lean` in that order first.
-/

namespace GreedyLanes

open Finset TriangularGreedy

def spacing (M : ℕ) := 2*M+1
def firstTwo (M : ℕ) (A B : Finset ℕ) := A ∪ B.image (fun y => spacing M+y)
def support (M : ℕ) (A B C : Finset ℕ) := firstTwo M A B ∪ C.image (fun z => 2*spacing M+z)

private def lane (A B C : Finset ℕ) : ℕ → Finset ℕ
  | 0 => A
  | 1 => B
  | _+2 => C

private theorem lanes_with {P : Finset ℕ → Prop} {A B C : Finset ℕ}
    (ha : P A) (hb : P B) (hc : P C) (i : ℕ) : P (lane A B C i) := by
  cases i with
  | zero => exact ha
  | succ i => cases i with
    | zero => exact hb
    | succ i => exact hc

private theorem decompose_two {M x : ℕ} {A B : Finset ℕ} (C : Finset ℕ) (hx : x ∈ firstTwo M A B) :
    ∃ i < 2, ∃ u ∈ lane A B C i, spacing M*i+u = x := by
  rcases mem_union.mp hx with h | h
  · exact ⟨0,by decide,x,h,by simp⟩
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact ⟨1,by decide,y,hy,by simp⟩

private theorem decompose {M x : ℕ} {A B C : Finset ℕ} (hx : x ∈ support M A B C) :
    ∃ i < 3, ∃ u ∈ lane A B C i, spacing M*i+u = x := by
  rcases mem_union.mp hx with h | h
  · obtain ⟨i,hi,u,hu,e⟩ := decompose_two C h
    exact ⟨i,by omega,u,hu,e⟩
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ⟨2,by decide,z,hz,by rw [Nat.mul_comm]⟩

private theorem digit_small {A B C : Finset ℕ} {M i u : ℕ} (ha : A ⊆ range M)
    (hb : B ⊆ range M) (hc : C ⊆ range M) (hu : u ∈ lane A B C i) : 2*u < spacing M := by
  have h := mem_range.mp ((lanes_with (P := fun s => s ⊆ range M) ha hb hc i) hu)
  unfold spacing
  omega

theorem three_free_firstTwo {M : ℕ} {A B : Finset ℕ} (ha : A ⊆ range M) (hb : B ⊆ range M)
    (fa : ThreeFree A) (fb : ThreeFree B) : ThreeFree (firstTwo M A B) := by
  intro a hat b hbt c hct hab _ he
  obtain ⟨i,hi,x,hx,ex⟩ := decompose_two ∅ hat
  obtain ⟨j,hj,y,hy,ey⟩ := decompose_two ∅ hbt
  obtain ⟨k,hk,z,hz,ez⟩ := decompose_two ∅ hct
  have hr : (∅ : Finset ℕ) ⊆ range M := empty_subset _
  have low {p u} (hu : u ∈ lane A B ∅ p) := digit_small ha hb hr hu
  obtain ⟨hhigh,hlow⟩ := GreedyProduct.split_three (a:=i) (b:=j) (c:=k)
    (low hx) (low hy) (low hz) (by rwa [ex,ey,ez])
  have eij : i=j := by omega
  have ekj : k=j := by omega
  subst i
  subst k
  have hf := lanes_with (P := ThreeFree) fa fb (by simp [ThreeFree] : ThreeFree ∅) j
  exact hf _ hx _ hy _ hz (by omega) (by omega) hlow

theorem four_free {M : ℕ} {A B C : Finset ℕ} (ha : A ⊆ range M) (hb : B ⊆ range M)
    (hc : C ⊆ range M) (fa : ThreeFree A) (fb : ThreeFree B) (fc : ThreeFree C) :
    ((support M A B C : Finset ℕ) : Set ℕ).IsAPOfLengthFree (4 : ℕ) := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
  rintro ⟨a,d,hd,h⟩
  have ha' : a ∈ support M A B C := by simpa using h 0 (by decide)
  have hb' : a+d ∈ support M A B C := by simpa using h 1 (by decide)
  obtain ⟨i,hi,x,hx,ex⟩ := decompose ha'
  obtain ⟨j,hj,y,hy,ey⟩ := decompose hb'
  obtain ⟨k,hk,z,hz,ez⟩ := decompose (h 2 (by decide))
  obtain ⟨l,hl,w,hw,ew⟩ := decompose (h 3 (by decide))
  have low {p u} (hu : u ∈ lane A B C p) := digit_small ha hb hc hu
  obtain ⟨h₁,hxy⟩ := GreedyProduct.split_three (a:=i) (b:=j) (c:=k)
    (low hx) (low hy) (low hz) (by rw [ex,ey,ez]; omega)
  have h₂ := (GreedyProduct.split_three (a:=j) (b:=k) (c:=l)
    (low hy) (low hz) (low hw) (by rw [ey,ez,ew]; omega)).1
  have eij : i=j := by omega
  have ekj : k=j := by omega
  subst i
  subst k
  exact (lanes_with (P:=ThreeFree) fa fb fc j) _ hx _ hy _ hz (by omega) (by omega) hxy

theorem greedy {M : ℕ} {A B C : Finset ℕ} (ha : A ⊆ range M) (hb : B ⊆ range M)
    (_hc : C ⊆ range M) (fa : ThreeFree A) (fb : ThreeFree B)
    (partners : ∀ z∈C, ∃ x∈A, ∃ y∈B, x+z=2*y) :
    Greedy (support M A B C) (firstTwo M A B) := by
  refine ⟨subset_union_left,three_free_firstTwo ha hb fa fb,?_⟩
  intro v hv hn
  rcases mem_union.mp hv with h | h
  · exact (hn h).elim
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  obtain ⟨x,hx,y,hy,he⟩ := partners z hz
  refine ⟨x,mem_union_left _ hx,spacing M+y,mem_union_right _ (mem_image.mpr ⟨y,hy,rfl⟩),?_⟩
  have h₀ := mem_range.mp (ha hx)
  have h₁ := mem_range.mp (hb hy)
  unfold spacing
  omega

private theorem firstTwo_bound {M x : ℕ} {A B : Finset ℕ} (ha : A ⊆ range M)
    (hb : B ⊆ range M) (hx : x ∈ firstTwo M A B) : x < 2*spacing M := by
  rcases mem_union.mp hx with h | h
  · have := mem_range.mp (ha h)
    unfold spacing
    omega
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    have := mem_range.mp (hb hu)
    unfold spacing
    omega

theorem support_range {M : ℕ} {A B C : Finset ℕ} (ha : A ⊆ range M) (hb : B ⊆ range M)
    (hc : C ⊆ range M) : support M A B C ⊆ range (3*spacing M) := by
  intro x hx
  apply mem_range.mpr
  rcases mem_union.mp hx with h | h
  · have := firstTwo_bound ha hb h
    omega
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have := mem_range.mp (hc hz)
    unfold spacing
    omega

theorem firstTwo_card {M : ℕ} {A B : Finset ℕ} (ha : A ⊆ range M) :
    (firstTwo M A B).card = A.card+B.card := by
  have hd : Disjoint A (B.image (fun y => spacing M+y)) := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    have := mem_range.mp (ha hx)
    unfold spacing at *
    omega
  rw [firstTwo,card_union_of_disjoint hd,card_image_of_injective _ (fun a b e => Nat.add_left_cancel e)]

theorem support_card {M : ℕ} {A B C : Finset ℕ} (ha : A ⊆ range M) (hb : B ⊆ range M) :
    (support M A B C).card = A.card+B.card+C.card := by
  have hd : Disjoint (firstTwo M A B) (C.image (fun z => 2*spacing M+z)) := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    have := firstTwo_bound ha hb hx
    omega
  rw [support,card_union_of_disjoint hd,firstTwo_card ha,
    card_image_of_injective _ (fun a b e => Nat.add_left_cancel e)]

end GreedyLanes

namespace GreedyLanes

open Finset TriangularGreedy

/-- Two thin accepted lanes give a square number of distinct rejected sites. -/
theorem two_sparse_lanes_with_witness {A : Finset ℕ} {L : ℕ} (hL : 0<L)
    (ha : A ⊆ range L) (hf : ThreeFree A) : ∃ S G W : Finset ℕ,
    S ⊆ range (27*L^2) ∧ (S : Set ℕ).IsAPOfLengthFree (4 : ℕ) ∧ Greedy S G ∧
    W ⊆ S ∧ ThreeFree W ∧ W.card=A.card^2 ∧ S.card=2*A.card+A.card^2 ∧ G.card=2*A.card := by
  let X := A.image (fun a => 2*L-a)
  let Y := A.image (fun b => L+L*b)
  let Z := GreedyProduct.pack (2*L) A A
  let M := 4*L^2
  have hb (a) (h : a∈A) : a<L := mem_range.mp (ha h)
  have hsq : L ≤ L^2 := Nat.le_self_pow (by decide) _
  have hM : 0<L^2 := pow_pos hL _
  have hx : X ⊆ range M := by
    intro x h
    obtain ⟨a,ha',rfl⟩ := mem_image.mp h
    apply mem_range.mpr
    dsimp [M]
    omega
  have hy : Y ⊆ range M := by
    intro y h
    obtain ⟨b,hb',rfl⟩ := mem_image.mp h
    have := Nat.mul_le_mul_left L (hb _ hb').le
    apply mem_range.mpr
    dsimp [M]
    nlinarith
  have hz : Z ⊆ range M := by
    intro z h
    obtain ⟨b,hb',a,ha',rfl⟩ := GreedyProduct.mem_pack.mp h
    have := Nat.mul_le_mul_left (2*L) (hb _ hb').le
    have := hb _ ha'
    apply mem_range.mpr
    dsimp [M]
    nlinarith
  have xf : ThreeFree X := by
    intro x ex y ey z ez hxy hyz he
    obtain ⟨a,ha',rfl⟩ := mem_image.mp ex
    obtain ⟨b,hb',rfl⟩ := mem_image.mp ey
    obtain ⟨c,hc',rfl⟩ := mem_image.mp ez
    have := hb a ha'
    have := hb b hb'
    have := hb c hc'
    exact hf _ hc' _ hb' _ ha' (by omega) (by omega) (by omega)
  have yf : ThreeFree Y := by
    intro x ex y ey z ez hxy hyz he
    obtain ⟨a,ha',rfl⟩ := mem_image.mp ex
    obtain ⟨b,hb',rfl⟩ := mem_image.mp ey
    obtain ⟨c,hc',rfl⟩ := mem_image.mp ez
    exact hf _ ha' _ hb' _ hc' ((Nat.mul_lt_mul_left hL).mp (Nat.lt_of_add_lt_add_left hxy))
      ((Nat.mul_lt_mul_left hL).mp (Nat.lt_of_add_lt_add_left hyz))
      (Nat.mul_left_cancel hL (by nlinarith only [he]))
  have dig (a) (h : a∈A) : 2*a < 2*L := by have := hb _ h; omega
  have zf : ThreeFree Z := GreedyProduct.pack_three dig hf hf
  have witnesses (z) (h : z∈Z) : ∃ x∈X, ∃ y∈Y, x+z=2*y := by
    obtain ⟨b,hb',a,ha',rfl⟩ := GreedyProduct.mem_pack.mp h
    refine ⟨2*L-a,mem_image_of_mem _ ha',L+L*b,mem_image_of_mem _ hb',?_⟩
    have had : a ≤ 2*L := by have := hb _ ha'; omega
    have := Nat.sub_add_cancel had
    nlinarith
  have hxc : X.card=A.card := by
    apply card_image_of_injOn
    intro a ha' b hb' he
    have := hb _ ha'
    have := hb _ hb'
    change 2*L-a=2*L-b at he
    omega
  have hyc : Y.card=A.card := by
    apply card_image_of_injective
    intro a b he
    exact Nat.mul_left_cancel hL (Nat.add_left_cancel he)
  have hzc : Z.card=A.card*A.card := GreedyProduct.card_pack dig
  let W := Z.image (fun z => 2*spacing M+z)
  have wf : ThreeFree W := by
    intro x ex y ey z ez hxy hyz he
    obtain ⟨a,ha',rfl⟩ := mem_image.mp ex
    obtain ⟨b,hb',rfl⟩ := mem_image.mp ey
    obtain ⟨c,hc',rfl⟩ := mem_image.mp ez
    exact zf _ ha' _ hb' _ hc' (by omega) (by omega) (by omega)
  have wc : W.card=Z.card := card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)
  refine ⟨support M X Y Z,firstTwo M X Y,W,?_,four_free hx hy hz xf yf zf,
    greedy hx hy hz xf yf witnesses,Finset.subset_union_right,wf,?_,?_,?_⟩
  · apply (support_range hx hy hz).trans
    apply range_mono
    dsimp [M,spacing]
    omega
  · rw [wc,hzc,sq]
  · rw [support_card (C:=Z) hx hy,hxc,hyc,hzc,sq,two_mul]
  · rw [firstTwo_card (B:=Y) hx,hxc,hyc,two_mul]

theorem two_sparse_lanes {A : Finset ℕ} {L : ℕ} (hL : 0<L) (ha : A ⊆ range L)
    (hf : ThreeFree A) : ∃ S G : Finset ℕ, S ⊆ range (27*L^2) ∧
    (S : Set ℕ).IsAPOfLengthFree (4 : ℕ) ∧ Greedy S G ∧ A.card^2 ≤ S.card ∧
    G.card=2*A.card := by
  obtain ⟨S,G,W,hS,hfS,hG,_,_,_,hSc,hGc⟩ := two_sparse_lanes_with_witness hL ha hf
  exact ⟨S,G,hS,hfS,hG,by omega,hGc⟩

end GreedyLanes

namespace GreedyLane

/-- The finite sphere bound in dimension 3e+4 supplies one extra power of
the digit range d, enough to dominate any prescribed multiplicative constant. -/
private theorem behrend_power (e H T : ℕ) :
    ∃ (L : ℕ) (A : Finset ℕ), T ≤ L ∧ 0 < L ∧ A ⊆ Finset.range L ∧ A.Nonempty ∧
      TriangularGreedy.ThreeFree A ∧ H * L^e < A.card^(e+1) := by
  let b := 3*e+1
  let n := b+3
  let d := H*2^(n*e) + n + T + 1
  let L := (2*d-1)^n
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hn0 : 0 < n := by omega
  have hd : 0 < d := by dsimp [d]; omega
  have hnd : n ≤ d := by dsimp [d]; omega
  have hTd : T ≤ d := by dsimp [d]; omega
  have hD : H*2^(n*e) < d := by dsimp [d]; omega
  have hpow : b*(e+1) = n*e+1 := by dsimp [n,b]; ring
  obtain ⟨A,hA,hcard,hfree⟩ := rothNumberNat_spec L
  have hsphere : (d : ℝ)^(n-2) / (n : ℝ) ≤ (A.card : ℝ) := by
    rw [hcard]
    exact Behrend.bound_aux (d := d) (n := n) hd.ne' hn
  have hprod : (d : ℝ)^(n-2) ≤ (A.card : ℝ) * (n : ℝ) :=
    (div_le_iff₀ (by exact_mod_cast hn0 : (0 : ℝ) < (n : ℝ))).mp hsphere
  have hint : d^(n-2) ≤ A.card*n := by exact_mod_cast hprod
  have hsize : d^b ≤ A.card := by
    apply Nat.le_of_mul_le_mul_right _ hn0
    calc
      d^b*n ≤ d^b*d := Nat.mul_le_mul_left _ hnd
      _ = d^(n-2) := by rw [show n-2=b+1 by dsimp [n]; omega]; exact (pow_succ d b).symm
      _ ≤ A.card*n := hint
  have hnon : A.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Nat.pow_pos hd) hsize)
  have hbase : 0 < 2*d-1 := by omega
  have hL : T ≤ L := calc
    T ≤ d := hTd
    _ ≤ 2*d-1 := by omega
    _ = (2*d-1)^1 := by simp
    _ ≤ (2*d-1)^n := Nat.pow_le_pow_right hbase (by omega)
  have h3 : TriangularGreedy.ThreeFree A := by
    intro x hx y hy z hz hxy hyz he
    have h := threeAPFree_iff_eq_right.mp hfree hx hy hz (by omega)
    omega
  refine ⟨L,A,hL,Nat.pow_pos hbase,hA,hnon,h3,?_⟩
  have hrange : L^e ≤ (2*d)^(n*e) := by
    change ((2*d-1)^n)^e ≤ (2*d)^(n*e)
    rw [← pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  calc
    H * L^e ≤ H * (2*d)^(n*e) := Nat.mul_le_mul_left _ hrange
    _ = (H * 2^(n*e)) * d^(n*e) := by rw [mul_pow]; ac_rfl
    _ < d * d^(n*e) := Nat.mul_lt_mul_of_pos_right hD (Nat.pow_pos hd)
    _ = d^(n*e+1) := by rw [pow_succ, Nat.mul_comm]
    _ = (d^b)^(e+1) := by rw [← pow_mul, hpow]
    _ ≤ A.card^(e+1) := Nat.pow_le_pow_left hsize _

theorem behrend_input_nonempty (p : ℕ) (hp : 2 ≤ p) (H T : ℕ) :
    ∃ (L : ℕ) (A : Finset ℕ), T ≤ L ∧ 0 < L ∧ A ⊆ Finset.range L ∧ A.Nonempty ∧
      TriangularGreedy.ThreeFree A ∧ H*(L^2)^(p-1)*A.card < (A.card^2)^p := by
  obtain ⟨L,A,hT,hL,hA,hne,h3,hbig⟩ := behrend_power (2*(p-1)) H T
  refine ⟨L,A,hT,hL,hA,hne,h3,?_⟩
  calc
    H*(L^2)^(p-1)*A.card = (H*L^(2*(p-1)))*A.card := by rw [pow_mul]
    _ < A.card^(2*(p-1)+1)*A.card := Nat.mul_lt_mul_of_pos_right hbig (Finset.card_pos.mpr hne)
    _ = (A.card^2)^p := by
      rw [← pow_succ, ← pow_mul, show 2*(p-1)+1+1 = 2*p by omega]

theorem behrend_input (p : ℕ) (hp : 2 ≤ p) (H T : ℕ) :
    ∃ (L : ℕ) (A : Finset ℕ), T ≤ L ∧ 0 < L ∧ A ⊆ Finset.range L ∧
      TriangularGreedy.ThreeFree A ∧ H*(L^2)^(p-1)*A.card < (A.card^2)^p := by
  obtain ⟨L,A,hT,hL,hA,_,h3,hbig⟩ := behrend_input_nonempty p hp H T
  exact ⟨L,A,hT,hL,hA,h3,hbig⟩

end GreedyLane

namespace GreedyLanes

/-- Any three-free digit sets satisfying the stated power estimate give arbitrarily
    large four-free sets on which increasing greedy misses the density bound. -/
theorem all_density_powers_of_behrend (p : ℕ)
    (hA : ∀ H T : ℕ, ∃ (L : ℕ) (A : Finset ℕ), T ≤ L ∧ 0 < L ∧
      A ⊆ Finset.range L ∧ TriangularGreedy.ThreeFree A ∧
      H * (L^2)^(p-1) * A.card < (A.card^2)^p) (C T : ℕ) :
    ∃ N ≥ T, ∃ S G : Finset ℕ, S ⊆ Finset.range N ∧ G ⊆ Finset.range N ∧
      (S : Set ℕ).IsAPOfLengthFree (4 : ℕ) ∧ TriangularGreedy.Greedy S G ∧
      C * G.card * N^(p-1) < S.card^p := by
  obtain ⟨L, A, hT, hL, ha, hf, hgap⟩ := hA (2*C*27^(p-1)) T
  obtain ⟨S, G, hS, hfour, hgreedy, hSc, hGc⟩ := two_sparse_lanes hL ha hf
  have hLL : L ≤ L^2 := by
    simpa [pow_two] using Nat.mul_le_mul_left L (show 1 ≤ L by omega)
  refine ⟨27*L^2, by omega, S, G, hS, hgreedy.1.trans hS, hfour, hgreedy, ?_⟩
  rw [hGc]
  calc
    C * (2 * A.card) * (27*L^2)^(p-1) =
        (2*C*27^(p-1)) * (L^2)^(p-1) * A.card := by rw [mul_pow]; ring
    _ < (A.card^2)^p := hgap
    _ ≤ S.card^p := Nat.pow_le_pow_left hSc p

/-- No fixed integer density power at least two gives an increasing-greedy
    extraction bound on all four-term-progression-free supports. -/
theorem all_density_powers (p : ℕ) (hp : 2 ≤ p) (C T : ℕ) :
    ∃ N ≥ T, ∃ S G : Finset ℕ, S ⊆ Finset.range N ∧ G ⊆ Finset.range N ∧
      (S : Set ℕ).IsAPOfLengthFree (4 : ℕ) ∧ TriangularGreedy.Greedy S G ∧
      C * G.card * N^(p-1) < S.card^p :=
  all_density_powers_of_behrend p (GreedyLane.behrend_input p hp) C T

end GreedyLanes

namespace GreedyLanes

private def addOne (S : Finset ℕ) : Finset ℕ := S.image (fun x => x+1)

private theorem addOne_card (S : Finset ℕ) : (addOne S).card = S.card := by
  apply Finset.card_image_of_injective
  intro a b h
  exact Nat.add_right_cancel h

private theorem mem_addOne {S : Finset ℕ} {x : ℕ} : x+1 ∈ addOne S ↔ x ∈ S := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
    exact Nat.add_right_cancel he ▸ hy
  · exact fun h => Finset.mem_image_of_mem _ h

private theorem addOne_in_Icc {S : Finset ℕ} {N : ℕ} (h : S ⊆ Finset.range N) :
    addOne S ⊆ Finset.Icc 1 N := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  have hlt := Finset.mem_range.mp (h hy)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem addOne_three {S : Finset ℕ} (hf : TriangularGreedy.ThreeFree S) :
    TriangularGreedy.ThreeFree (addOne S) := by
  intro x hx y hy z hz hxy hyz he
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
  exact hf a ha b hb c hc (by omega) (by omega) (by omega)

private theorem addOne_greedy {S G : Finset ℕ} (hg : TriangularGreedy.Greedy S G) :
    TriangularGreedy.Greedy (addOne S) (addOne G) := by
  refine ⟨Finset.image_subset_image hg.1, addOne_three hg.2.1, ?_⟩
  intro x hx hmiss
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨a,ha,b,hb,hab,hby,he⟩ := hg.2.2 y hy (fun h => hmiss (mem_addOne.mpr h))
  exact ⟨a+1,mem_addOne.mpr ha,b+1,mem_addOne.mpr hb,by omega,by omega,by omega⟩

private theorem addOne_four {S : Finset ℕ} (hf : (S : Set ℕ).IsAPOfLengthFree (4 : ℕ)) :
    (addOne S : Set ℕ).IsAPOfLengthFree (4 : ℕ) := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
  rintro ⟨a,d,hd,h⟩
  have hfirst : a ∈ addOne S := by simpa using h 0 (by decide)
  obtain ⟨u, _, he⟩ := Finset.mem_image.mp hfirst
  change u + 1 = a at he
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide) hf
  refine ⟨u,d,hd,?_⟩
  intro i hi
  apply mem_addOne.mp
  rw [show u + i*d + 1 = a + i*d by omega]
  exact h i hi

/-- On the interval from 1 to N, increasing greedy fails every fixed integer
density-power extraction inequality for arbitrarily large N. -/
theorem interval_density_powers (p : ℕ) (hp : 2 ≤ p) (C T : ℕ) :
    ∃ N ≥ T, ∃ S G : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ G ⊆ Finset.Icc 1 N ∧
      (S : Set ℕ).IsAPOfLengthFree (4 : ℕ) ∧ TriangularGreedy.Greedy S G ∧
      C * G.card * N^(p-1) < S.card^p := by
  obtain ⟨N,hN,S,G,hS,hG,hfour,hgreedy,hgap⟩ := all_density_powers p hp C T
  refine ⟨N,hN,addOne S,addOne G,addOne_in_Icc hS,addOne_in_Icc hG,
    addOne_four hfour, addOne_greedy hgreedy, ?_⟩
  simpa only [addOne_card] using hgap

end GreedyLanes

namespace GreedyLanes

/-- On arbitrarily large intervals, the density returned by increasing greedy can
    fall below any fixed positive multiple of any nonnegative power of the input
    density, even when the input has no four-term arithmetic progression. -/
theorem all_real_density_powers (p C : ℝ) (hp : 0 ≤ p) (_hC : 0 < C) (T : ℕ) :
    ∃ N ≥ T, 0 < N ∧ ∃ S G : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ G ⊆ Finset.Icc 1 N ∧
      (S : Set ℕ).IsAPOfLengthFree (4 : ℕ) ∧ TriangularGreedy.Greedy S G ∧
      C * ((G.card : ℝ) / N) < ((S.card : ℝ) / N)^p := by
  let m := ⌈p⌉₊
  obtain ⟨N, hT, S, G, hS, hG, hfour, hgreedy, hgap⟩ :=
    interval_density_powers (m+2) (by omega) ⌈C⌉₊ (T+1)
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsize : S.card ≤ N := by simpa using Finset.card_le_card hS
  have hunit : (S.card : ℝ) / N ≤ 1 := by
    apply (div_le_iff₀ hN).2
    simpa using (show (S.card : ℝ) ≤ (N : ℝ) by exact_mod_cast hsize)
  have hpq : p ≤ ((m+2 : ℕ) : ℝ) := by
    have hceil : p ≤ (m : ℝ) := Nat.le_ceil p
    push_cast
    linarith
  rw [show m+2-1 = m+1 by omega] at hgap
  have hbound : (⌈C⌉₊ : ℝ) * ((G.card : ℝ)/N) < ((S.card : ℝ)/N)^(m+2) := by
    rw [div_pow]
    apply (lt_div_iff₀ (pow_pos hN _)).2
    calc
      (⌈C⌉₊ : ℝ) * ((G.card : ℝ)/N) * (N : ℝ)^(m+2) =
          (⌈C⌉₊ : ℝ) * G.card * (N : ℝ)^(m+1) := by
        rw [pow_succ (N : ℝ) (m+1)]
        field_simp [ne_of_gt hN] <;> ring
      _ < (S.card : ℝ)^(m+2) := by exact_mod_cast hgap
  refine ⟨N, by omega, by omega, S, G, hS, hG, hfour, hgreedy, ?_⟩
  calc
    C * ((G.card : ℝ) / N) ≤ (⌈C⌉₊ : ℝ) * ((G.card : ℝ) / N) :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
    _ < ((S.card : ℝ) / N)^(m+2) := hbound
    _ ≤ ((S.card : ℝ) / N)^p := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' (by positivity) hunit hp hpq

end GreedyLanes

#print axioms GreedyLanes.four_free
#print axioms GreedyLanes.greedy
#print axioms GreedyLanes.support_card
#print axioms GreedyLanes.two_sparse_lanes_with_witness
#print axioms GreedyLanes.two_sparse_lanes
#print axioms GreedyLane.behrend_input
#print axioms GreedyLanes.all_density_powers_of_behrend
#print axioms GreedyLanes.all_density_powers
#print axioms GreedyLanes.interval_density_powers
#print axioms GreedyLanes.all_real_density_powers
