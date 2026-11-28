import DenseGreedy

/-!
# Increasing greedy selection in carry-free products

Pack a high digit `t` and a low digit `s` as `K*t+s`, where `2*s<K` for
every low digit. Any three-term progression projects to a (possibly constant
or decreasing) progression in each coordinate. Four-free factors therefore
give a four-free product, and increasing greedy selection factors exactly.
For each rejected product point, a rejected coordinate supplies its two
earlier greedy partners, while an accepted coordinate is held constant.

The extremal application uses an arbitrary maximum four-free set for the high
digits. At any requested finite approximation ratio, a fixed choice of low
digits supplies examples for every sufficiently large ambient interval. Their
sizes are within a factor depending on the requested ratio of the four-free
maximum. This leaves the behavior of greedy on exact maximizers open.

Compile the companion `DenseGreedy.lean` first and include its compiled
directory in `LEAN_PATH`. Both files use the pinned Left to Solve environment.
The initial greedy rule was proposed in project notes 195318 and 195327.
-/

namespace GreedyProduct

open Finset TriangularGreedy

/-- Store the low digit in a carry-free interval and order the high digits first. -/
def pack (K : ℕ) (T S : Finset ℕ) : Finset ℕ :=
  (T ×ˢ S).image fun p => K*p.1+p.2

theorem mem_pack {K x : ℕ} {T S : Finset ℕ} :
    x ∈ pack K T S ↔ ∃ t ∈ T, ∃ s ∈ S, K*t+s=x := by
  constructor
  · intro h
    obtain ⟨⟨t,s⟩,hp,he⟩ := Finset.mem_image.mp h
    exact ⟨t,(Finset.mem_product.mp hp).1,s,(Finset.mem_product.mp hp).2,he⟩
  · rintro ⟨t,ht,s,hs,he⟩
    exact Finset.mem_image.mpr ⟨(t,s),Finset.mem_product.mpr ⟨ht,hs⟩,he⟩

private theorem unpack {K a b x y : ℕ} (hx : x<K) (hy : y<K)
    (h : K*a+x=K*b+y) : a=b ∧ x=y := by
  have hxy := congrArg (· % K) h
  simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hxy
  exact ⟨Nat.mul_left_cancel (by omega : 0<K) (by omega : K*a=K*b), hxy⟩

theorem card_pack {K : ℕ} {T S : Finset ℕ} (hs : ∀ s ∈ S, 2*s<K) :
    (pack K T S).card=T.card*S.card := by
  unfold pack
  rw [Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨a,x⟩ hax ⟨b,y⟩ hby h
  have hx := hs x (Finset.mem_product.mp hax).2
  have hy := hs y (Finset.mem_product.mp hby).2
  have e := unpack (show x<K by omega) (show y<K by omega) h
  exact Prod.ext e.1 e.2

theorem split_three {K a b c x y z : ℕ} (hx : 2*x<K) (hy : 2*y<K) (hz : 2*z<K)
    (h : (K*a+x)+(K*c+z)=2*(K*b+y)) : a+c=2*b ∧ x+z=2*y := by
  apply unpack (by omega : x+z<K) hy
  nlinarith only [h]

theorem pack_subset {K : ℕ} {T S U V : Finset ℕ} (ht : T ⊆ U) (hs : S ⊆ V) :
    pack K T S ⊆ pack K U V := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_pack.mp hx
  exact mem_pack.mpr ⟨a, ht ha, b, hs hb, rfl⟩

/-- The symmetry of a triple allows a low digit to run in either direction. -/
private theorem constant_three {T : Finset ℕ} (hf : ThreeFree T)
    {a b c : ℕ} (ha : a∈T) (hb : b∈T) (hc : c∈T) (h : a+c=2*b) : a=b := by
  rcases lt_trichotomy a b with hh | e | hh
  · exact (hf _ ha _ hb _ hc hh (by omega) h).elim
  · exact e
  · exact (hf _ hc _ hb _ ha (by omega) hh (by omega)).elim

theorem pack_three {K : ℕ} {T S : Finset ℕ} (hs : ∀ s ∈ S, 2*s<K)
    (htf : ThreeFree T) (hsf : ThreeFree S) : ThreeFree (pack K T S) := by
  intro a ha b hb c hc hab _ he
  obtain ⟨a',ha',x,hx,rfl⟩ := mem_pack.mp ha
  obtain ⟨b',hb',y,hy,rfl⟩ := mem_pack.mp hb
  obtain ⟨c',hc',z,hz,rfl⟩ := mem_pack.mp hc
  obtain ⟨e₁,e₂⟩ := split_three (hs _ hx) (hs _ hy) (hs _ hz) he
  have eq₁ := constant_three htf ha' hb' hc' e₁
  have eq₂ := constant_three hsf hx hy hz e₂
  simp only [eq₁,eq₂,lt_self_iff_false] at hab

/-- An accepted coordinate stays constant; a rejected coordinate supplies earlier partners. -/
private theorem partners {T U : Finset ℕ} (g : Greedy T U) {t : ℕ} (ht : t∈T) :
    ∃ a∈U, ∃ b∈U, a+t=2*b ∧ ((a=b ∧ b=t) ∨ (a<b ∧ b<t)) := by
  by_cases hm : t∈U
  · exact ⟨t,hm,t,hm,by omega,Or.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨a,ha,b,hb,hab,hbt,he⟩ := g.2.2 _ ht hm
    exact ⟨a,ha,b,hb,he,Or.inr ⟨hab,hbt⟩⟩

theorem pack_greedy {K : ℕ} {T S U V : Finset ℕ} (hs : ∀ s ∈ S, 2*s<K)
    (gt : Greedy T U) (gs : Greedy S V) : Greedy (pack K T S) (pack K U V) := by
  refine ⟨pack_subset gt.1 gs.1,pack_three (fun s h => hs s (gs.1 h)) gt.2.1 gs.2.1,?_⟩
  intro z hz hnot
  obtain ⟨t,ht,s,hmem,rfl⟩ := mem_pack.mp hz
  obtain ⟨a,ha,b,hb,he,hab⟩ := partners gt ht
  obtain ⟨x,hx,y,hy,hf,hxy⟩ := partners gs hmem
  have hk : 0<K := by have := hs s hmem; omega
  refine ⟨K*a+x,mem_pack.mpr ⟨a,ha,x,hx,rfl⟩,K*b+y,mem_pack.mpr ⟨b,hb,y,hy,rfl⟩,?_⟩
  have e : (K*a+x)+(K*t+s)=2*(K*b+y) := by
    calc
      _ = K*(a+t)+(x+s) := by ring
      _ = _ := by rw [he,hf]; ring
  rcases hab with ⟨rfl,rfl⟩ | ⟨hab,hbt⟩ <;> rcases hxy with ⟨rfl,rfl⟩ | ⟨hxy,hys⟩
  · exact (hnot (mem_pack.mpr ⟨_,ha,_,hx,rfl⟩)).elim
  · exact ⟨by omega,by omega,e⟩
  · have h₁ := Nat.mul_lt_mul_of_pos_left hab hk
    have h₂ := Nat.mul_lt_mul_of_pos_left hbt hk
    exact ⟨by omega,by omega,e⟩
  · have h₁ := Nat.mul_lt_mul_of_pos_left hab hk
    have h₂ := Nat.mul_lt_mul_of_pos_left hbt hk
    exact ⟨by omega,by omega,e⟩

end GreedyProduct

namespace GreedyProduct

private lemma exclude_increasing_four {U : Finset ℕ}
    (hU : (U : Set ℕ).IsAPOfLengthFree (4 : ℕ)) {a b c e : ℕ}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (he : e ∈ U)
    (hab : a < b) (h₁ : a + c = 2 * b) (h₂ : b + e = 2 * c) : False := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide) hU
  refine ⟨a, b - a, by omega, ?_⟩
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with h | h | h | h
  · subst i
    simpa using ha
  · subst i
    rw [show a + 1 * (b - a) = b by omega]
    exact hb
  · subst i
    rw [show a + 2 * (b - a) = c by omega]
    exact hc
  · subst i
    rw [show a + 3 * (b - a) = e by omega]
    exact he

/-- A coordinate progression in a four-free digit set is constant, even when
    its digits were read in descending order. -/
private lemma four_coordinate_eq {U : Finset ℕ}
    (hU : (U : Set ℕ).IsAPOfLengthFree (4 : ℕ)) {a b c e : ℕ}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (he : e ∈ U)
    (h₁ : a + c = 2 * b) (h₂ : b + e = 2 * c) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (exclude_increasing_four hU ha hb hc he hab h₁ h₂).elim
  · exact hab
  · exact (exclude_increasing_four hU he hc hb ha (by omega) (by omega) (by omega)).elim

/-- Packing two four-free digit sets without carries preserves four-freeness. -/
theorem pack_four {K : ℕ} {T S : Finset ℕ} (hs : ∀ s ∈ S, 2 * s < K)
    (hT : (T : Set ℕ).IsAPOfLengthFree (4 : ℕ))
    (hS : (S : Set ℕ).IsAPOfLengthFree (4 : ℕ)) :
    (pack K T S : Set ℕ).IsAPOfLengthFree (4 : ℕ) := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
  rintro ⟨a, d, hd, h⟩
  have ha : a ∈ pack K T S := by simpa using h 0 (by decide)
  have hb : a + d ∈ pack K T S := by simpa using h 1 (by decide)
  obtain ⟨t₀, ht₀, s₀, hs₀, e₀⟩ := mem_pack.mp ha
  obtain ⟨t₁, ht₁, s₁, hs₁, e₁⟩ := mem_pack.mp hb
  obtain ⟨t₂, ht₂, s₂, hs₂, e₂⟩ := mem_pack.mp (h 2 (by decide))
  obtain ⟨t₃, ht₃, s₃, hs₃, e₃⟩ := mem_pack.mp (h 3 (by decide))
  obtain ⟨htA, hsA⟩ := split_three (a := t₀) (b := t₁) (c := t₂)
    (hs _ hs₀) (hs _ hs₁) (hs _ hs₂) (by rw [e₀, e₁, e₂]; omega)
  obtain ⟨htB, hsB⟩ := split_three (a := t₁) (b := t₂) (c := t₃)
    (hs _ hs₁) (hs _ hs₂) (hs _ hs₃) (by rw [e₁, e₂, e₃]; omega)
  have et := four_coordinate_eq hT ht₀ ht₁ ht₂ ht₃ htA htB
  have es := four_coordinate_eq hS hs₀ hs₁ hs₂ hs₃ hsA hsB
  rw [et, es, e₁] at e₀
  omega

end GreedyProduct

namespace GreedyProduct

open Finset TriangularGreedy

/-- For any nonempty four-free carrier, the packed support is four-free, the
greedy output is known exactly, and the competing three-free subset retains
the prescribed advantage. -/
theorem pack_example {q L K m : ℕ} {T S B W : Finset ℕ}
    (h : DoubleGreedy.Example q L S B W) (hk : 2*L<K) (ht : T ⊆ Icc 1 m)
    (h4 : (T : Set ℕ).IsAPOfLengthFree (4 : ℕ)) (hne : T.Nonempty) :
    ∃ X Y Z : Finset ℕ, DoubleGreedy.Example q (K*m+L) X Y Z ∧ X.card=T.card*S.card := by
  obtain ⟨hs,hs4,hg,hw,hw3,hr⟩ := h
  have hd (s) (hh : s∈S) : 2*s<K := by
    have := (Finset.mem_Icc.mp (hs hh)).2
    omega
  obtain ⟨U,gu⟩ := greedy_exists T
  have hupos : 0<U.card := by
    obtain ⟨t,ht'⟩ := hne
    by_cases hm : t∈U
    · exact Finset.card_pos.mpr ⟨t,hm⟩
    · obtain ⟨a,ha,_⟩ := gu.2.2 t ht' hm
      exact Finset.card_pos.mpr ⟨a,ha⟩
  refine ⟨pack K T S, pack K U B, pack K U W, ?_,card_pack hd⟩
  refine ⟨?_,pack_four hd h4 hs4,pack_greedy hd gu hg,pack_subset gu.1 hw,
    pack_three (fun s hh => hd s (hw hh)) gu.2.1 hw3,?_⟩
  · intro v hv
    obtain ⟨t,htt,s,hss,rfl⟩ := mem_pack.mp hv
    have ht' := (Finset.mem_Icc.mp (ht htt)).2
    have ⟨hp,hle⟩ := Finset.mem_Icc.mp (hs hss)
    have := Nat.mul_le_mul_left K ht'
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · rw [card_pack (fun s hh => hd s (hg.1 hh)),card_pack (fun s hh => hd s (hw hh))]
    simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hr hupos

end GreedyProduct

namespace GreedyProduct

open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2

private theorem max_four_mul_le (s m : ℕ) : r 4 (s*m) ≤ s * r 4 m := by
  induction s with
  | zero =>
    obtain ⟨T, ht, _, hcard⟩ := extremizer (by decide : 1 < 4) 0
    have hzero : T.card ≤ 0 := by simpa using Finset.card_le_card ht
    simpa [hcard] using hzero
  | succ s ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (maxCard_add_le 4 (s*m) m).trans (Nat.add_le_add_right ih _)

/-- At every sufficiently large scale there is a bad greedy example carrying
a fixed positive fraction of the four-term-progression-free extremal size. -/
theorem extremal_arbitrarily_bad (q : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ N in Filter.atTop, ∃ S B W : Finset ℕ,
      DoubleGreedy.Example q N S B W ∧ r 4 N ≤ C*S.card := by
  obtain ⟨L, S, B, W, h, hdense⟩ := DoubleGreedy.dense_arbitrarily_bad q
  let K := 2*L+1
  have hk : 2*L < K := by dsimp [K]; omega
  have hK : 0 < K := by omega
  have hD : 0 < 2*K := by omega
  have hs : 0 < S.card := by
    by_contra! hz
    have he : S.card = 0 := by omega
    simp [he] at hdense
  refine ⟨2*K+1, by omega, ?_⟩
  apply Filter.eventually_atTop.2
  refine ⟨(L+2*K+1)*(2*K), ?_⟩
  intro N hN
  let m := N / (2*K)
  have hm : L+2*K+1 ≤ m := (Nat.le_div_iff_mul_le hD).2 hN
  have hfloor : m*(2*K) ≤ N := Nat.div_mul_le_self N (2*K)
  have hceil : N < (m+1)*(2*K) :=
    Nat.lt_mul_of_div_lt (show N / (2*K) < m+1 by dsimp [m]; omega) hD
  have hL : L ≤ K*m := (show L ≤ m by omega).trans (Nat.le_mul_of_pos_left m hK)
  have hfit : K*m+L ≤ N := calc
    K*m+L ≤ K*m+K*m := Nat.add_le_add_left hL _
    _ = m*(2*K) := by ring
    _ ≤ N := hfloor
  have hcover : N ≤ (2*K+1)*m := calc
    N ≤ (m+1)*(2*K) := hceil.le
    _ = (2*K)*m + 2*K := by ring
    _ ≤ (2*K)*m + m := Nat.add_le_add_left (by omega) _
    _ = (2*K+1)*m := by ring
  obtain ⟨T, ht, hfree, hcard⟩ := extremizer (by decide : 1 < 4) m
  have hsmall : S.card ≤ r 4 m := card_le_maxCard
    (h.1.trans (Finset.Icc_subset_Icc_right (by omega : L ≤ m))) h.2.1
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨X,Y,Z,hX,hsize⟩ := pack_example h hk ht hfree hne
  refine ⟨X,Y,Z,⟨hX.1.trans (Finset.Icc_subset_Icc_right hfit), hX.2⟩, ?_⟩
  have hscale : r 4 m ≤ X.card := by
    rw [hsize, ← hcard]
    exact Nat.le_mul_of_pos_right _ hs
  exact ((maxCard_monotone 4 hcover).trans (max_four_mul_le (2*K+1) m)).trans
    (Nat.mul_le_mul_left _ hscale)

end GreedyProduct

#print axioms GreedyProduct.mem_pack
#print axioms GreedyProduct.card_pack
#print axioms GreedyProduct.split_three
#print axioms GreedyProduct.pack_three
#print axioms GreedyProduct.pack_greedy
#print axioms GreedyProduct.pack_four
#print axioms GreedyProduct.pack_example
#print axioms GreedyProduct.extremal_arbitrarily_bad
