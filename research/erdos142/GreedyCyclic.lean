import GreedyProduct

/-!
# A density obstruction for increasing greedy selection

Take the nine base-21 digits `D = {0,1,2,5,6,7,9,10,12}`.
At every length `t`, the set of integers with all digits in `D` has cardinality
`9^t` and avoids four-term arithmetic progressions. Increasing greedy selects
exactly the numbers with digits in `{0,1,5,6}`, a set of cardinality `4^t`.

The greedy density is `(4/21)^t` and the support density is `(9/21)^t`.
The integer inequality `4^20 * 21^19 < 9^39` implies that the greedy density
can fall below any fixed positive multiple of the support density raised to
`39/20`. Smaller exponents have the same obstruction. The result concerns
increasing greedy selection on four-free sets. It leaves open the comparison
of the extremal densities and extraction using other selection rules.

A modular digit test forces all low digits of a progression to coincide.
Stripping them reduces the progression to the high digits. A rejected
coordinate supplies two earlier greedy partners, so the scan factors.

Compile the companions `DenseGreedy.lean` and `GreedyProduct.lean`, in that
order, and include their output directory in `LEAN_PATH`. The greedy
selection rule comes from Left to Solve project notes 195318 and 195327.
-/

namespace GreedyCyclic

open Finset TriangularGreedy
open GreedyProduct (pack mem_pack pack_subset)

def ModThree (K : ℕ) (B : Finset ℕ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, (a+c)%K=(2*b)%K → a=b ∧ b=c

def ModFour (K : ℕ) (D : Finset ℕ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, (a+c)%K=(2*b)%K → (b+d)%K=(2*c)%K →
    a=b ∧ b=c ∧ c=d

theorem midpoint_mod {K a b c x y z : ℕ} (h : (K*a+x)+(K*c+z)=2*(K*b+y)) :
    (x+z)%K=(2*y)%K := by
  have e : K*(a+c)+(x+z)=K*(2*b)+2*y := by nlinarith only [h]
  simpa only [Nat.mul_add_mod_self_left] using congrArg (· % K) e

theorem high_midpoint {K a b c x : ℕ} (hk : 0<K)
    (h : (K*a+x)+(K*c+x)=2*(K*b+x)) : a+c=2*b := by
  exact Nat.mul_left_cancel hk (by nlinarith only [h])

theorem card_pack {K : ℕ} {T D : Finset ℕ} (hd : ∀ x∈D, x<K) :
    (pack K T D).card=T.card*D.card := by
  unfold GreedyProduct.pack
  rw [Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨a,x⟩ hax ⟨b,y⟩ hby h
  have hx := hd x (Finset.mem_product.mp hax).2
  have hy := hd y (Finset.mem_product.mp hby).2
  change K*a+x=K*b+y at h
  have hxy := congrArg (· % K) h
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at hxy
  exact Prod.ext (Nat.mul_left_cancel (by omega : 0<K) (by omega : K*a=K*b)) hxy

private theorem three_pack {K : ℕ} {U B : Finset ℕ} (hk : 0<K) (hu : ThreeFree U)
    (hB : ModThree K B) : ThreeFree (pack K U B) := by
  intro a ha b hb c hc hab hbc he
  obtain ⟨t₀,ht₀,s₀,hs₀,rfl⟩ := mem_pack.mp ha
  obtain ⟨t₁,ht₁,s₁,hs₁,rfl⟩ := mem_pack.mp hb
  obtain ⟨t₂,ht₂,s₂,hs₂,rfl⟩ := mem_pack.mp hc
  obtain ⟨e₁,e₂⟩ := hB _ hs₀ _ hs₁ _ hs₂ (midpoint_mod he)
  subst s₀
  subst s₂
  exact hu _ ht₀ _ ht₁ _ ht₂
    ((Nat.mul_lt_mul_left hk).mp (Nat.lt_of_add_lt_add_right hab))
    ((Nat.mul_lt_mul_left hk).mp (Nat.lt_of_add_lt_add_right hbc))
    (high_midpoint hk he)

/-- An accepted coordinate stays constant; a rejected coordinate supplies earlier partners. -/
private theorem partners {T U : Finset ℕ} (g : Greedy T U) {t : ℕ} (ht : t∈T) :
    ∃ a∈U, ∃ b∈U, a+t=2*b ∧ ((a=b ∧ b=t) ∨ (a<b ∧ b<t)) := by
  by_cases hm : t∈U
  · exact ⟨t,hm,t,hm,by omega,Or.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨a,ha,b,hb,hab,hbt,he⟩ := g.2.2 _ ht hm
    exact ⟨a,ha,b,hb,he,Or.inr ⟨hab,hbt⟩⟩

theorem pack_greedy {K : ℕ} {T U S V : Finset ℕ} (hk : 0<K)
    (gt : Greedy T U) (gs : Greedy S V) (hv : ModThree K V) : Greedy (pack K T S) (pack K U V) := by
  refine ⟨pack_subset gt.1 gs.1,three_pack hk gt.2.1 hv,?_⟩
  intro z hz hnot
  obtain ⟨t,ht,s,hmem,rfl⟩ := mem_pack.mp hz
  obtain ⟨a,ha,b,hb,he,hab⟩ := partners gt ht
  obtain ⟨x,hx,y,hy,hf,hxy⟩ := partners gs hmem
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

end GreedyCyclic

namespace GreedyCyclic

/-- A modular progression among the four low digits is constant. After
cancelling this common digit, an increasing progression remains in the carrier. -/
theorem pack_four {K : ℕ} {T D : Finset ℕ} (hk : 0 < K)
    (hT : (T : Set ℕ).IsAPOfLengthFree (4 : ℕ)) (hD : ModFour K D) :
    (GreedyProduct.pack K T D : Set ℕ).IsAPOfLengthFree (4 : ℕ) := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
  rintro ⟨a, d, hd, h⟩
  have ha : a ∈ GreedyProduct.pack K T D := by simpa using h 0 (by decide)
  have hb : a+d ∈ GreedyProduct.pack K T D := by simpa using h 1 (by decide)
  obtain ⟨t₀, ht₀, s₀, hs₀, e₀⟩ := GreedyProduct.mem_pack.mp ha
  obtain ⟨t₁, ht₁, s₁, hs₁, e₁⟩ := GreedyProduct.mem_pack.mp hb
  obtain ⟨t₂, ht₂, s₂, hs₂, e₂⟩ := GreedyProduct.mem_pack.mp (h 2 (by decide))
  obtain ⟨t₃, ht₃, s₃, hs₃, e₃⟩ := GreedyProduct.mem_pack.mp (h 3 (by decide))
  have habc : (K*t₀+s₀)+(K*t₂+s₂) = 2*(K*t₁+s₁) := by rw [e₀,e₁,e₂]; omega
  have hbcd : (K*t₁+s₁)+(K*t₃+s₃) = 2*(K*t₂+s₂) := by rw [e₁,e₂,e₃]; omega
  obtain ⟨e01,e12,e23⟩ := hD _ hs₀ _ hs₁ _ hs₂ _ hs₃ (midpoint_mod habc) (midpoint_mod hbcd)
  subst s₁
  subst s₂
  subst s₃
  have hmid₁ := high_midpoint hk habc
  have hmid₂ := high_midpoint hk hbcd
  have hlt : t₀ < t₁ := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_left K hle
    omega
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide) hT
  refine ⟨t₀, t₁-t₀, by omega, ?_⟩
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · simpa using ht₀
  · rwa [show t₀+1*(t₁-t₀) = t₁ by omega]
  · rwa [show t₀+2*(t₁-t₀) = t₂ by omega]
  · rwa [show t₀+3*(t₁-t₀) = t₃ by omega]

end GreedyCyclic

namespace GreedyCyclic

open Finset TriangularGreedy GreedyProduct

private theorem pack_range {K M : ℕ} {T D : Finset ℕ}
    (ht : T ⊆ range M) (hd : ∀ x ∈ D, x<K) :
    pack K T D ⊆ range (K*M) := by
  intro x hx
  obtain ⟨j, hj, b, hb, rfl⟩ := mem_pack.mp hx
  apply mem_range.mpr
  calc
    K*j+b < K*j+K := Nat.add_lt_add_left (hd _ hb) _
    _ = K*(j+1) := (Nat.mul_succ K j).symm
    _ ≤ K*M := Nat.mul_le_mul_left _ (mem_range.mp (ht hj))

private theorem singleton_four : (({0} : Finset ℕ) : Set ℕ).IsAPOfLengthFree (4 : ℕ) := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
  rintro ⟨a,d,hd,h⟩
  have hzero : a+d=0 := by simpa using h 1 (by decide)
  omega

/-- At exponent t, the support consists of length-t radix-K strings over D,
    and its increasing greedy subset consists of the strings over B. -/
theorem digit_powers (D B : Finset ℕ) (K : ℕ) (hk : 0<K)
    (hd : ∀ x ∈ D, x<K) (hg : Greedy D B) (hB : ModThree K B) (hD : ModFour K D) (t : ℕ) :
    ∃ S G : Finset ℕ, S ⊆ range (K^t) ∧ G ⊆ range (K^t) ∧
      (S : Set ℕ).IsAPOfLengthFree (4 : ℕ) ∧ Greedy S G ∧
      S.card=D.card^t ∧ G.card=B.card^t := by
  induction t with
  | zero =>
    refine ⟨{0}, {0}, by simp, by simp, singleton_four, ?_, by simp, by simp⟩
    simp [Greedy, ThreeFree]
  | succ t ih =>
    obtain ⟨S, G, hS, hG, hfour, hgreedy, hSc, hGc⟩ := ih
    have hBd : ∀ x ∈ B, x<K := fun x hx => hd x (hg.1 hx)
    refine ⟨pack K S D, pack K G B, ?_, ?_, GreedyCyclic.pack_four hk hfour hD,
      GreedyCyclic.pack_greedy hk hgreedy hg hB, ?_, ?_⟩
    · rw [pow_succ']
      exact pack_range hS hd
    · rw [pow_succ']
      exact pack_range hG hBd
    · rw [GreedyCyclic.card_pack hd, hSc, pow_succ]
    · rw [GreedyCyclic.card_pack hBd, hGc, pow_succ]

end GreedyCyclic

namespace GreedyCyclic

open Finset TriangularGreedy

/-- Any strict inequality of natural bases eventually defeats every fixed factor. -/
theorem exists_large_power {a b : ℕ} (hab : a < b) (C T : ℕ) :
    ∃ t ≥ T, C * a ^ t < b ^ t := by
  by_cases ha : a = 0
  · subst a
    refine ⟨T + 1, by omega, ?_⟩
    simpa [pow_succ] using (pow_pos hab (T+1))
  have hpos : 0 < a := by omega
  have hbin (n : ℕ) : (a + n) * a ^ n ≤ a * b ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := Nat.mul_le_mul_left (a+n) (show a+1 ≤ b by omega)
      have hcoeff : (a + (n+1)) * a ≤ (a+n) * b := calc
        (a + (n+1)) * a = (a+n)*a + a := by ring
        _ ≤ (a+n)*a + (a+n) := by omega
        _ = (a+n)*(a+1) := by ring
        _ ≤ (a+n)*b := hstep
      rw [pow_succ, pow_succ]
      calc
        (a + (n+1)) * (a^n * a) = ((a+(n+1))*a) * a^n := by ring
        _ ≤ ((a+n)*b) * a^n := Nat.mul_le_mul_right _ hcoeff
        _ = ((a+n)*a^n)*b := by ring
        _ ≤ (a*b^n)*b := Nat.mul_le_mul_right _ ih
        _ = a*(b^n*b) := by ring
  let t := C*a + T + 1
  have hscale : C*a < a+t := by dsimp [t]; omega
  have hstrict := (Nat.mul_lt_mul_of_pos_right hscale (pow_pos hpos t)).trans_le (hbin t)
  refine ⟨t, by dsimp [t]; omega, ?_⟩
  by_contra! h
  have hback := Nat.mul_le_mul_left a h
  rw [show (C*a) * a^t = a * (C*a^t) by ring] at hstrict
  exact (not_lt_of_ge hback) hstrict

/-- A strict gap for one radix alphabet rules out the stated density bound
    for every constant and at arbitrarily large tensor exponents. -/
theorem digit_density_counterexamples (D B : Finset ℕ) (K : ℕ) (hk : 0 < K)
    (hd : ∀ x ∈ D, x < K) (hg : Greedy D B) (hB : ModThree K B) (hD : ModFour K D)
    (u v : ℕ) (_hvu : v ≤ u) (_hv : 0 < v)
    (hgap : B.card ^ v * K ^ (u-v) < D.card ^ u) (C T : ℕ) :
    ∃ t ≥ T, ∃ S G : Finset ℕ, S ⊆ range (K^t) ∧ G ⊆ range (K^t) ∧
      (S : Set ℕ).IsAPOfLengthFree (4 : ℕ) ∧ Greedy S G ∧
      S.card = D.card^t ∧ G.card = B.card^t ∧
      C * G.card^v * (K^t)^(u-v) < S.card^u := by
  obtain ⟨t, ht, hbound⟩ := exists_large_power hgap C T
  obtain ⟨S, G, hS, hG, hfour, hgreedy, hSc, hGc⟩ := digit_powers D B K hk hd hg hB hD t
  refine ⟨t, ht, S, G, hS, hG, hfour, hgreedy, hSc, hGc, ?_⟩
  rw [hSc, hGc]
  calc
    C * (B.card^t)^v * (K^t)^(u-v) = C * (B.card^v * K^(u-v))^t := by
      rw [mul_pow]
      simp only [← pow_mul, Nat.mul_comm t v, Nat.mul_comm t (u-v), Nat.mul_assoc]
    _ < (D.card^u)^t := hbound
    _ = (D.card^t)^u := by rw [← pow_mul, ← pow_mul, Nat.mul_comm u t]

end GreedyCyclic

namespace GreedyCyclic

open Finset TriangularGreedy

def digits21 : Finset ℕ := {0,1,2,5,6,7,9,10,12}
def greedy21 : Finset ℕ := {0,1,5,6}

theorem seed21 :
    (∀ x ∈ digits21, x < 21) ∧ Greedy digits21 greedy21 ∧
    ModThree 21 greedy21 ∧ ModFour 21 digits21 ∧
    digits21.card=9 ∧ greedy21.card=4 := by
  unfold Greedy ThreeFree ModThree ModFour
  decide

/-- Powers of the nine base-21 digits give exact greedy sizes at every scale. -/
theorem powers21 (t : ℕ) :
    ∃ S G : Finset ℕ, S ⊆ range (21^t) ∧ G ⊆ range (21^t) ∧
      (S : Set ℕ).IsAPOfLengthFree (4 : ℕ) ∧ Greedy S G ∧ S.card=9^t ∧ G.card=4^t := by
  obtain ⟨hd,hg,hb,hf,h9,h4⟩ := seed21
  simpa only [h9,h4] using digit_powers digits21 greedy21 21 (by decide) hd hg hb hf t

theorem seed21_exponent : 4^20 * 21^19 < 9^39 := by decide

end GreedyCyclic

namespace GreedyCyclic

open Finset TriangularGreedy

/-- For every fixed factor and every starting scale, there is a larger
base-21 example at which the proposed exponent 39/20 fails. The inequality
is written over natural numbers by raising both sides to the twentieth power. -/
theorem fails_39_over_20 (C T : ℕ) :
    ∃ t ≥ T, ∃ S G : Finset ℕ, S ⊆ range (21^t) ∧ G ⊆ range (21^t) ∧
      (S : Set ℕ).IsAPOfLengthFree (4 : ℕ) ∧ Greedy S G ∧ S.card=9^t ∧ G.card=4^t ∧
      C * G.card^20 * (21^t)^19 < S.card^39 := by
  obtain ⟨hd,hg,hb,hf,h9,h4⟩ := seed21
  have gap : greedy21.card^20 * 21^(39-20) < digits21.card^39 := by
    simpa only [h9,h4] using seed21_exponent
  simpa only [h9,h4] using digit_density_counterexamples digits21 greedy21 21 (by decide)
    hd hg hb hf 39 20 (by decide) (by decide) gap C T

end GreedyCyclic

#print axioms GreedyCyclic.midpoint_mod
#print axioms GreedyCyclic.pack_greedy
#print axioms GreedyCyclic.pack_four
#print axioms GreedyCyclic.digit_powers
#print axioms GreedyCyclic.digit_density_counterexamples
#print axioms GreedyCyclic.seed21
#print axioms GreedyCyclic.powers21
#print axioms GreedyCyclic.fails_39_over_20
