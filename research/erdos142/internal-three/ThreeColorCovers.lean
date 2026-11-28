import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Exact three-color covers of the published four-free supports from 81 to 142

For every listed support, three colors suffice to avoid any monochromatic nonconstant three-term progression, and two colors do not suffice. Each row includes the largest three-free witness as its first color class, a check of its cardinality, and a finite contradiction for two colors. The covers equivalence also permits overlapping classes.
-/

namespace ThreeAPColor

/-- A proper coloring makes every nonconstant three-term progression in S nonmonochromatic. -/
def Proper {α : Type*} (S : Finset ℕ) (f : ℕ → α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → b + (b-a) ∈ S →
    ¬ (f a = f b ∧ f b = f (b + (b-a)))

instance {α : Type*} [DecidableEq α] (S : Finset ℕ) (f : ℕ → α) : Decidable (Proper S f) := by
  unfold Proper
  infer_instance

def Colorable (S : Finset ℕ) (k : ℕ) : Prop := S = ∅ ∨ ∃ f : ℕ → Fin k, Proper S f

def Exact (S : Finset ℕ) (k : ℕ) : Prop := Colorable S k ∧ ∀ j < k, ¬ Colorable S j

def ThreeFree (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a < b → b + (b-a) ∉ A

/-- A cover may overlap. Assigning each covered point one of its sets gives a coloring. -/
theorem colorable_iff_cover (S : Finset ℕ) (k : ℕ) :
    Colorable S k ↔ ∃ sets : Fin k → Finset ℕ, (∀ i, ThreeFree (sets i)) ∧
      ∀ x ∈ S, ∃ i, x ∈ sets i := by
  classical
  constructor
  · rintro (rfl | ⟨f, hf⟩)
    · exact ⟨fun _ => ∅, by simp [ThreeFree], by simp⟩
    refine ⟨fun i => S.filter (fun x => f x = i), ?_, ?_⟩
    · intro i a ha b hb hab hc
      obtain ⟨haS, hai⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbS, hbi⟩ := Finset.mem_filter.mp hb
      obtain ⟨hcS, hci⟩ := Finset.mem_filter.mp hc
      exact hf a haS b hbS hab hcS ⟨hai.trans hbi.symm, hbi.trans hci.symm⟩
    · exact fun x hx => ⟨f x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  · rintro ⟨sets, hfree, hcover⟩
    by_cases he : S = ∅
    · exact Or.inl he
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨i₀, _⟩ := hcover w hw
    let f (x : ℕ) : Fin k := if hx : x ∈ S then (hcover x hx).choose else i₀
    have hmem (x : ℕ) (hx : x ∈ S) : x ∈ sets (f x) := by
      simpa [f, hx] using (hcover x hx).choose_spec
    refine Or.inr ⟨f, ?_⟩
    intro a ha b hb hab hc hm
    exact hfree (f b) a (hm.1 ▸ hmem a ha) b (hmem b hb) hab (hm.2.symm ▸ hmem _ hc)

theorem monotone {S : Finset ℕ} {j k : ℕ} (hj : j ≤ k) :
    Colorable S j → Colorable S k := by
  rintro (he | ⟨f, hf⟩)
  · exact Or.inl he
  refine Or.inr ⟨fun x => Fin.castLE hj (f x), ?_⟩
  intro a ha b hb hab hc h
  apply hf a ha b hb hab hc
  exact ⟨Fin.castLE_injective hj h.1, Fin.castLE_injective hj h.2⟩

theorem exact_succ {S : Finset ℕ} {k : ℕ} (hu : Colorable S (k+1))
    (hl : ¬ Colorable S k) : Exact S (k+1) :=
  ⟨hu, fun _ hj h => hl (monotone (by omega) h)⟩

theorem forbid0 {α : Type*} {a b c t : α} (h : ¬ (a=b ∧ b=c)) (hb : b=t) (hc : c=t) :
    a ≠ t := fun ha => h ⟨ha.trans hb.symm, hb.trans hc.symm⟩

theorem forbid1 {α : Type*} {a b c t : α} (h : ¬ (a=b ∧ b=c)) (ha : a=t) (hc : c=t) :
    b ≠ t := fun hb => h ⟨ha.trans hb.symm, hb.trans hc.symm⟩

theorem forbid2 {α : Type*} {a b c t : α} (h : ¬ (a=b ∧ b=c)) (ha : a=t) (hb : b=t) :
    c ≠ t := fun hc => h ⟨ha.trans hb.symm, hb.trans hc.symm⟩

theorem colors1 (c : Fin 1) : c = 0 := Subsingleton.elim _ _
theorem colors2 (c : Fin 2) : c = 0 ∨ c = 1 := by fin_cases c <;> decide
theorem colors3 (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide

end ThreeAPColor

namespace ThreeAPColor

def swapTwo (c : Fin 2) : Fin 2 := if c = 0 then 1 else 0

private theorem swapTwice (c : Fin 2) : swapTwo (swapTwo c) = c := by
  fin_cases c <;> decide

private theorem swap_injective : Function.Injective swapTwo := by
  intro x y h
  simpa only [swapTwice] using congrArg swapTwo h

theorem noTwo_of_fixed {S : Finset ℕ} (p : ℕ) (hs : S ≠ ∅)
    (h : ∀ f : ℕ → Fin 2, Proper S f → f p = 0 → False) : ¬ Colorable S 2 := by
  rintro (he | ⟨f, hf⟩)
  · exact hs he
  rcases colors2 (f p) with hp | hp
  · exact h f hf hp
  · apply h (fun x => swapTwo (f x))
    · intro a ha b hb hab hc heq
      exact hf a ha b hb hab hc ⟨swap_injective heq.1, swap_injective heq.2⟩
    · simp [swapTwo, hp]

end ThreeAPColor

namespace ThreeAPColor.Published
open ThreeAPColor

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def support81 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 16, 18, 19, 24, 34, 35, 36, 40, 41, 42, 44, 45, 47, 55, 57, 58, 59, 62, 63, 64, 72, 73, 74, 76, 77, 79, 80, 81] : List ℕ).toFinset

def coloring81 (x : ℕ) : Fin 3 :=
  if (0x13200c6802400000d8066 : ℕ).testBit x then 0 else
  if (0x201000800901001000308 : ℕ).testBit x then 1 else 2

theorem upper81 : Colorable support81 3 :=
  Or.inr ⟨coloring81, by decide⟩

theorem lower81 : ¬ Colorable support81 2 := by
  apply noTwo_of_fixed 41 (by decide)
  intro f hf h0
  have e0 : ¬ (f 1 = f 2 ∧ f 2 = f 3) :=
    hf 1 (by decide) 2 (by decide) (by decide) (by decide)
  have e1 : ¬ (f 1 = f 3 ∧ f 3 = f 5) :=
    hf 1 (by decide) 3 (by decide) (by decide) (by decide)
  have e3 : ¬ (f 1 = f 8 ∧ f 8 = f 15) :=
    hf 1 (by decide) 8 (by decide) (by decide) (by decide)
  have e4 : ¬ (f 1 = f 10 ∧ f 10 = f 19) :=
    hf 1 (by decide) 10 (by decide) (by decide) (by decide)
  have e5 : ¬ (f 1 = f 18 ∧ f 18 = f 35) :=
    hf 1 (by decide) 18 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 1 = f 40 ∧ f 40 = f 79) :=
    hf 1 (by decide) 40 (by decide) (by decide) (by decide)
  have e8 : ¬ (f 1 = f 41 ∧ f 41 = f 81) :=
    hf 1 (by decide) 41 (by decide) (by decide) (by decide)
  have e9 : ¬ (f 2 = f 5 ∧ f 5 = f 8) :=
    hf 2 (by decide) 5 (by decide) (by decide) (by decide)
  have e12 : ¬ (f 2 = f 10 ∧ f 10 = f 18) :=
    hf 2 (by decide) 10 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 2 = f 41 ∧ f 41 = f 80) :=
    hf 2 (by decide) 41 (by decide) (by decide) (by decide)
  have e17 : ¬ (f 3 = f 9 ∧ f 9 = f 15) :=
    hf 3 (by decide) 9 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 3 = f 19 ∧ f 19 = f 35) :=
    hf 3 (by decide) 19 (by decide) (by decide) (by decide)
  have e20 : ¬ (f 3 = f 40 ∧ f 40 = f 77) :=
    hf 3 (by decide) 40 (by decide) (by decide) (by decide)
  have e21 : ¬ (f 3 = f 41 ∧ f 41 = f 79) :=
    hf 3 (by decide) 41 (by decide) (by decide) (by decide)
  have e22 : ¬ (f 3 = f 42 ∧ f 42 = f 81) :=
    hf 3 (by decide) 42 (by decide) (by decide) (by decide)
  have e23 : ¬ (f 5 = f 10 ∧ f 10 = f 15) :=
    hf 5 (by decide) 10 (by decide) (by decide) (by decide)
  have e27 : ¬ (f 6 = f 8 ∧ f 8 = f 10) :=
    hf 6 (by decide) 8 (by decide) (by decide) (by decide)
  have e32 : ¬ (f 6 = f 40 ∧ f 40 = f 74) :=
    hf 6 (by decide) 40 (by decide) (by decide) (by decide)
  have e33 : ¬ (f 6 = f 41 ∧ f 41 = f 76) :=
    hf 6 (by decide) 41 (by decide) (by decide) (by decide)
  have e45 : ¬ (f 9 = f 41 ∧ f 41 = f 73) :=
    hf 9 (by decide) 41 (by decide) (by decide) (by decide)
  have e46 : ¬ (f 9 = f 44 ∧ f 44 = f 79) :=
    hf 9 (by decide) 44 (by decide) (by decide) (by decide)
  have e52 : ¬ (f 10 = f 45 ∧ f 45 = f 80) :=
    hf 10 (by decide) 45 (by decide) (by decide) (by decide)
  have e55 : ¬ (f 15 = f 44 ∧ f 44 = f 73) :=
    hf 15 (by decide) 44 (by decide) (by decide) (by decide)
  have e56 : ¬ (f 15 = f 47 ∧ f 47 = f 79) :=
    hf 15 (by decide) 47 (by decide) (by decide) (by decide)
  have e60 : ¬ (f 18 = f 40 ∧ f 40 = f 62) :=
    hf 18 (by decide) 40 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 18 = f 41 ∧ f 41 = f 64) :=
    hf 18 (by decide) 41 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 18 = f 45 ∧ f 45 = f 72) :=
    hf 18 (by decide) 45 (by decide) (by decide) (by decide)
  have e63 : ¬ (f 18 = f 47 ∧ f 47 = f 76) :=
    hf 18 (by decide) 47 (by decide) (by decide) (by decide)
  have e72 : ¬ (f 35 = f 41 ∧ f 41 = f 47) :=
    hf 35 (by decide) 41 (by decide) (by decide) (by decide)
  have e81 : ¬ (f 40 = f 41 ∧ f 41 = f 42) :=
    hf 40 (by decide) 41 (by decide) (by decide) (by decide)
  have e85 : ¬ (f 41 = f 44 ∧ f 44 = f 47) :=
    hf 41 (by decide) 44 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 41 = f 59 ∧ f 59 = f 77) :=
    hf 41 (by decide) 59 (by decide) (by decide) (by decide)
  have e94 : ¬ (f 45 = f 59 ∧ f 59 = f 73) :=
    hf 45 (by decide) 59 (by decide) (by decide) (by decide)
  have e95 : ¬ (f 45 = f 62 ∧ f 62 = f 79) :=
    hf 45 (by decide) 62 (by decide) (by decide) (by decide)
  have e96 : ¬ (f 45 = f 63 ∧ f 63 = f 81) :=
    hf 45 (by decide) 63 (by decide) (by decide) (by decide)
  have e99 : ¬ (f 47 = f 63 ∧ f 63 = f 79) :=
    hf 47 (by decide) 63 (by decide) (by decide) (by decide)
  have e100 : ¬ (f 47 = f 64 ∧ f 64 = f 81) :=
    hf 47 (by decide) 64 (by decide) (by decide) (by decide)
  have e106 : ¬ (f 63 = f 72 ∧ f 72 = f 81) :=
    hf 63 (by decide) 72 (by decide) (by decide) (by decide)
  have e107 : ¬ (f 64 = f 72 ∧ f 72 = f 80) :=
    hf 64 (by decide) 72 (by decide) (by decide) (by decide)
  have e111 : ¬ (f 73 = f 76 ∧ f 76 = f 79) :=
    hf 73 (by decide) 76 (by decide) (by decide) (by decide)
  have e113 : ¬ (f 74 = f 77 ∧ f 77 = f 80) :=
    hf 74 (by decide) 77 (by decide) (by decide) (by decide)
  have e114 : ¬ (f 77 = f 79 ∧ f 79 = f 81) :=
    hf 77 (by decide) 79 (by decide) (by decide) (by decide)
  have e115 : ¬ (f 79 = f 80 ∧ f 80 = f 81) :=
    hf 79 (by decide) 80 (by decide) (by decide) (by decide)
  rcases colors2 (f 47) with h1 | h2
  ·
    have h3 : f 35 = 1 := (colors2 _).resolve_left (forbid0 e72 h0 h1)
    have h4 : f 44 = 1 := (colors2 _).resolve_left (forbid1 e85 h0 h1)
    rcases colors2 (f 79) with h5 | h6
    ·
      have h7 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e21 h0 h5)
      have h8 : f 15 = 1 := (colors2 _).resolve_left (forbid0 e56 h1 h5)
      have h10 : f 9 = 0 := (colors2 _).resolve_right (forbid1 e17 h7 h8)
      have h13 : f 73 = 0 := (colors2 _).resolve_right (forbid2 e55 h8 h4)
      exact e45 ⟨h10.trans h0.symm, h0.trans h13.symm⟩
    ·
      have h14 : f 9 = 0 := (colors2 _).resolve_right (forbid0 e46 h4 h6)
      have h16 : f 73 = 1 := (colors2 _).resolve_left (forbid2 e45 h14 h0)
      have h17 : f 15 = 0 := (colors2 _).resolve_right (forbid0 e55 h4 h16)
      have h18 : f 76 = 0 := (colors2 _).resolve_right (forbid1 e111 h16 h6)
      have h19 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e17 h14 h17)
      have h21 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e33 h0 h18)
      have h22 : f 18 = 1 := (colors2 _).resolve_left (forbid0 e63 h1 h18)
      have h23 : f 19 = 0 := (colors2 _).resolve_right (forbid1 e18 h19 h3)
      have h27 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e5 h22 h3)
      have h28 : f 10 = 1 := (colors2 _).resolve_left (forbid1 e4 h27 h23)
      have h39 : f 8 = 1 := (colors2 _).resolve_left (forbid1 e3 h27 h17)
      exact e27 ⟨h21.trans h39.symm, h39.trans h28.symm⟩
  ·
    rcases colors2 (f 79) with h42 | h43
    ·
      have h44 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e21 h0 h42)
      rcases colors2 (f 81) with h45 | h46
      ·
        have h47 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e8 h0 h45)
        have h48 : f 77 = 1 := (colors2 _).resolve_left (forbid0 e114 h42 h45)
        have h49 : f 80 = 1 := (colors2 _).resolve_left (forbid1 e115 h42 h45)
        have h50 : f 2 = 0 := (colors2 _).resolve_right (forbid1 e0 h47 h44)
        have h51 : f 5 = 0 := (colors2 _).resolve_right (forbid2 e1 h47 h44)
        have h53 : f 40 = 0 := (colors2 _).resolve_right (forbid1 e20 h44 h48)
        have h55 : f 74 = 0 := (colors2 _).resolve_right (forbid0 e113 h48 h49)
        have h56 : f 8 = 1 := (colors2 _).resolve_left (forbid2 e9 h50 h51)
        have h59 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e32 h53 h55)
        have h63 : f 15 = 0 := (colors2 _).resolve_right (forbid2 e3 h47 h56)
        have h64 : f 10 = 0 := (colors2 _).resolve_right (forbid2 e27 h59 h56)
        exact e23 ⟨h51.trans h64.symm, h64.trans h63.symm⟩
      ·
        have h73 : f 42 = 0 := (colors2 _).resolve_right (forbid1 e22 h44 h46)
        have h74 : f 64 = 0 := (colors2 _).resolve_right (forbid1 e100 h2 h46)
        have h76 : f 40 = 1 := (colors2 _).resolve_left (forbid0 e81 h0 h73)
        have h77 : f 18 = 1 := (colors2 _).resolve_left (forbid0 e61 h0 h74)
        have h79 : f 77 = 0 := (colors2 _).resolve_right (forbid2 e20 h44 h76)
        have h80 : f 62 = 0 := (colors2 _).resolve_right (forbid2 e60 h77 h76)
        have h81 : f 76 = 0 := (colors2 _).resolve_right (forbid2 e63 h77 h2)
        have h82 : f 59 = 1 := (colors2 _).resolve_left (forbid1 e87 h0 h79)
        have h83 : f 45 = 1 := (colors2 _).resolve_left (forbid0 e95 h80 h42)
        have h87 : f 73 = 1 := (colors2 _).resolve_left (forbid0 e111 h81 h42)
        exact e94 ⟨h83.trans h82.symm, h82.trans h87.symm⟩
    ·
      have h90 : f 63 = 0 := (colors2 _).resolve_right (forbid1 e99 h2 h43)
      rcases colors2 (f 81) with h92 | h93
      ·
        have h94 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e8 h0 h92)
        have h95 : f 45 = 1 := (colors2 _).resolve_left (forbid0 e96 h90 h92)
        have h96 : f 72 = 1 := (colors2 _).resolve_left (forbid1 e106 h90 h92)
        have h99 : f 40 = 0 := (colors2 _).resolve_right (forbid1 e7 h94 h43)
        have h100 : f 18 = 0 := (colors2 _).resolve_right (forbid0 e62 h95 h96)
        have h101 : f 62 = 0 := (colors2 _).resolve_right (forbid1 e95 h95 h43)
        exact e60 ⟨h100.trans h99.symm, h99.trans h101.symm⟩
      ·
        have h108 : f 64 = 0 := (colors2 _).resolve_right (forbid1 e100 h2 h93)
        have h110 : f 80 = 0 := (colors2 _).resolve_right (forbid1 e115 h43 h93)
        have h111 : f 18 = 1 := (colors2 _).resolve_left (forbid0 e61 h0 h108)
        have h113 : f 72 = 1 := (colors2 _).resolve_left (forbid1 e107 h108 h110)
        have h117 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e15 h0 h110)
        have h118 : f 10 = 0 := (colors2 _).resolve_right (forbid1 e12 h117 h111)
        have h121 : f 45 = 0 := (colors2 _).resolve_right (forbid1 e62 h111 h113)
        exact e52 ⟨h118.trans h121.symm, h121.trans h110.symm⟩

theorem chromatic81 : Exact support81 3 :=
  exact_succ (k := 2) upper81 lower81
theorem first_class_size81 : (support81.filter (fun x => coloring81 x = 0)).card = 19 := by decide

#print axioms chromatic81
#print axioms first_class_size81

def support82 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 14, 16, 18, 19, 21, 22, 29, 32, 34, 37, 38, 41, 43, 44, 46, 48, 49, 56, 62, 63, 65, 66, 67, 71, 73, 74, 77, 78, 79, 81, 82] : List ℕ).toFinset

def coloring82 (x : ℕ) : Fin 3 :=
  if (0xc48a0002122120450066 : ℕ).testBit x then 0 else
  if (0x204c101080000284108 : ℕ).testBit x then 1 else 2

theorem upper82 : Colorable support82 3 :=
  Or.inr ⟨coloring82, by decide⟩

theorem lower82 : ¬ Colorable support82 2 := by
  apply noTwo_of_fixed 34 (by decide)
  intro f hf h0
  have e10 : ¬ (f 2 = f 5 ∧ f 5 = f 8) :=
    hf 2 (by decide) 5 (by decide) (by decide) (by decide)
  have e13 : ¬ (f 2 = f 18 ∧ f 18 = f 34) :=
    hf 2 (by decide) 18 (by decide) (by decide) (by decide)
  have e14 : ¬ (f 2 = f 29 ∧ f 29 = f 56) :=
    hf 2 (by decide) 29 (by decide) (by decide) (by decide)
  have e20 : ¬ (f 3 = f 22 ∧ f 22 = f 41) :=
    hf 3 (by decide) 22 (by decide) (by decide) (by decide)
  have e21 : ¬ (f 3 = f 34 ∧ f 34 = f 65) :=
    hf 3 (by decide) 34 (by decide) (by decide) (by decide)
  have e25 : ¬ (f 5 = f 21 ∧ f 21 = f 37) :=
    hf 5 (by decide) 21 (by decide) (by decide) (by decide)
  have e26 : ¬ (f 5 = f 34 ∧ f 34 = f 63) :=
    hf 5 (by decide) 34 (by decide) (by decide) (by decide)
  have e35 : ¬ (f 8 = f 21 ∧ f 21 = f 34) :=
    hf 8 (by decide) 21 (by decide) (by decide) (by decide)
  have e37 : ¬ (f 8 = f 37 ∧ f 37 = f 66) :=
    hf 8 (by decide) 37 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 8 = f 43 ∧ f 43 = f 78) :=
    hf 8 (by decide) 43 (by decide) (by decide) (by decide)
  have e49 : ¬ (f 14 = f 18 ∧ f 18 = f 22) :=
    hf 14 (by decide) 18 (by decide) (by decide) (by decide)
  have e52 : ¬ (f 14 = f 44 ∧ f 44 = f 74) :=
    hf 14 (by decide) 44 (by decide) (by decide) (by decide)
  have e53 : ¬ (f 14 = f 46 ∧ f 46 = f 78) :=
    hf 14 (by decide) 46 (by decide) (by decide) (by decide)
  have e54 : ¬ (f 14 = f 48 ∧ f 48 = f 82) :=
    hf 14 (by decide) 48 (by decide) (by decide) (by decide)
  have e60 : ¬ (f 18 = f 37 ∧ f 37 = f 56) :=
    hf 18 (by decide) 37 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 18 = f 46 ∧ f 46 = f 74) :=
    hf 18 (by decide) 46 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 18 = f 48 ∧ f 48 = f 78) :=
    hf 18 (by decide) 48 (by decide) (by decide) (by decide)
  have e63 : ¬ (f 19 = f 34 ∧ f 34 = f 49) :=
    hf 19 (by decide) 34 (by decide) (by decide) (by decide)
  have e64 : ¬ (f 19 = f 41 ∧ f 41 = f 63) :=
    hf 19 (by decide) 41 (by decide) (by decide) (by decide)
  have e71 : ¬ (f 21 = f 43 ∧ f 43 = f 65) :=
    hf 21 (by decide) 43 (by decide) (by decide) (by decide)
  have e75 : ¬ (f 22 = f 34 ∧ f 34 = f 46) :=
    hf 22 (by decide) 34 (by decide) (by decide) (by decide)
  have e76 : ¬ (f 22 = f 44 ∧ f 44 = f 66) :=
    hf 22 (by decide) 44 (by decide) (by decide) (by decide)
  have e77 : ¬ (f 22 = f 48 ∧ f 48 = f 74) :=
    hf 22 (by decide) 48 (by decide) (by decide) (by decide)
  have e78 : ¬ (f 29 = f 46 ∧ f 46 = f 63) :=
    hf 29 (by decide) 46 (by decide) (by decide) (by decide)
  have e83 : ¬ (f 34 = f 41 ∧ f 41 = f 48) :=
    hf 34 (by decide) 41 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 34 = f 48 ∧ f 48 = f 62) :=
    hf 34 (by decide) 48 (by decide) (by decide) (by decide)
  have e85 : ¬ (f 34 = f 56 ∧ f 56 = f 78) :=
    hf 34 (by decide) 56 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 38 = f 41 ∧ f 41 = f 44) :=
    hf 38 (by decide) 41 (by decide) (by decide) (by decide)
  have e88 : ¬ (f 38 = f 43 ∧ f 43 = f 48) :=
    hf 38 (by decide) 43 (by decide) (by decide) (by decide)
  have e93 : ¬ (f 44 = f 46 ∧ f 46 = f 48) :=
    hf 44 (by decide) 46 (by decide) (by decide) (by decide)
  have e95 : ¬ (f 46 = f 56 ∧ f 56 = f 66) :=
    hf 46 (by decide) 56 (by decide) (by decide) (by decide)
  have e96 : ¬ (f 46 = f 62 ∧ f 62 = f 78) :=
    hf 46 (by decide) 62 (by decide) (by decide) (by decide)
  have e97 : ¬ (f 48 = f 63 ∧ f 63 = f 78) :=
    hf 48 (by decide) 63 (by decide) (by decide) (by decide)
  have e99 : ¬ (f 49 = f 56 ∧ f 56 = f 63) :=
    hf 49 (by decide) 56 (by decide) (by decide) (by decide)
  have e110 : ¬ (f 66 = f 74 ∧ f 74 = f 82) :=
    hf 66 (by decide) 74 (by decide) (by decide) (by decide)
  rcases colors2 (f 48) with h1 | h2
  ·
    have h3 : f 41 = 1 := (colors2 _).resolve_left (forbid1 e83 h0 h1)
    have h4 : f 62 = 1 := (colors2 _).resolve_left (forbid2 e84 h0 h1)
    rcases colors2 (f 78) with h5 | h6
    ·
      have h8 : f 56 = 1 := (colors2 _).resolve_left (forbid1 e85 h0 h5)
      have h9 : f 63 = 1 := (colors2 _).resolve_left (forbid1 e97 h1 h5)
      have h12 : f 49 = 0 := (colors2 _).resolve_right (forbid0 e99 h8 h9)
      have h13 : f 19 = 0 := (colors2 _).resolve_right (forbid0 e64 h3 h9)
      exact e63 ⟨h13.trans h0.symm, h0.trans h12.symm⟩
    ·
      have h17 : f 46 = 0 := (colors2 _).resolve_right (forbid0 e96 h4 h6)
      have h18 : f 22 = 1 := (colors2 _).resolve_left (forbid0 e75 h0 h17)
      have h19 : f 44 = 1 := (colors2 _).resolve_left (forbid0 e93 h17 h1)
      have h20 : f 3 = 0 := (colors2 _).resolve_right (forbid0 e20 h18 h3)
      have h22 : f 38 = 0 := (colors2 _).resolve_right (forbid0 e87 h3 h19)
      have h23 : f 65 = 1 := (colors2 _).resolve_left (forbid2 e21 h20 h0)
      have h27 : f 43 = 1 := (colors2 _).resolve_left (forbid1 e88 h22 h1)
      have h28 : f 21 = 0 := (colors2 _).resolve_right (forbid0 e71 h27 h23)
      have h37 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e39 h27 h6)
      exact e35 ⟨h37.trans h28.symm, h28.trans h0.symm⟩
  ·
    rcases colors2 (f 78) with h38 | h39
    ·
      have h40 : f 56 = 1 := (colors2 _).resolve_left (forbid1 e85 h0 h38)
      rcases colors2 (f 46) with h41 | h42
      ·
        have h43 : f 14 = 1 := (colors2 _).resolve_left (forbid0 e53 h41 h38)
        have h44 : f 22 = 1 := (colors2 _).resolve_left (forbid0 e75 h0 h41)
        have h47 : f 18 = 0 := (colors2 _).resolve_right (forbid1 e49 h43 h44)
        have h50 : f 74 = 0 := (colors2 _).resolve_right (forbid2 e77 h44 h2)
        exact e61 ⟨h47.trans h41.symm, h41.trans h50.symm⟩
      ·
        have h54 : f 44 = 0 := (colors2 _).resolve_right (forbid0 e93 h42 h2)
        have h55 : f 66 = 0 := (colors2 _).resolve_right (forbid2 e95 h42 h40)
        have h56 : f 22 = 1 := (colors2 _).resolve_left (forbid0 e76 h54 h55)
        have h58 : f 74 = 0 := (colors2 _).resolve_right (forbid2 e77 h56 h2)
        have h60 : f 14 = 1 := (colors2 _).resolve_left (forbid0 e52 h54 h58)
        have h61 : f 82 = 1 := (colors2 _).resolve_left (forbid2 e110 h55 h58)
        exact e54 ⟨h60.trans h2.symm, h2.trans h61.symm⟩
    ·
      have h65 : f 18 = 0 := (colors2 _).resolve_right (forbid0 e62 h2 h39)
      have h66 : f 63 = 0 := (colors2 _).resolve_right (forbid1 e97 h2 h39)
      have h67 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e13 h65 h0)
      have h68 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e26 h0 h66)
      have h69 : f 8 = 0 := (colors2 _).resolve_right (forbid2 e10 h67 h68)
      have h70 : f 21 = 1 := (colors2 _).resolve_left (forbid1 e35 h69 h0)
      have h71 : f 37 = 0 := (colors2 _).resolve_right (forbid2 e25 h68 h70)
      have h72 : f 66 = 1 := (colors2 _).resolve_left (forbid2 e37 h69 h71)
      have h73 : f 56 = 1 := (colors2 _).resolve_left (forbid2 e60 h65 h71)
      have h74 : f 46 = 0 := (colors2 _).resolve_right (forbid0 e95 h73 h72)
      have h75 : f 29 = 0 := (colors2 _).resolve_right (forbid1 e14 h67 h73)
      exact e78 ⟨h75.trans h74.symm, h74.trans h66.symm⟩

theorem chromatic82 : Exact support82 3 :=
  exact_succ (k := 2) upper82 lower82
theorem first_class_size82 : (support82.filter (fun x => coloring82 x = 0)).card = 19 := by decide

#print axioms chromatic82
#print axioms first_class_size82

def support83 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 17, 18, 19, 23, 30, 32, 35, 36, 38, 39, 40, 43, 46, 48, 50, 58, 59, 62, 64, 65, 66, 72, 73, 75, 76, 77, 81, 82, 83] : List ℕ).toFinset

def coloring83 (x : ℕ) : Fin 3 :=
  if (0xa1b014c04008140848300 : ℕ).testBit x then 0 else
  if (0x2002000140580000044a : ℕ).testBit x then 1 else 2

theorem upper83 : Colorable support83 3 :=
  Or.inr ⟨coloring83, by decide⟩

theorem lower83 : ¬ Colorable support83 2 := by
  apply noTwo_of_fixed 40 (by decide)
  intro f hf h0
  have e50 : ¬ (f 10 = f 30 ∧ f 30 = f 50) :=
    hf 10 (by decide) 30 (by decide) (by decide) (by decide)
  have e51 : ¬ (f 10 = f 36 ∧ f 36 = f 62) :=
    hf 10 (by decide) 36 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 17 = f 30 ∧ f 30 = f 43) :=
    hf 17 (by decide) 30 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 17 = f 38 ∧ f 38 = f 59) :=
    hf 17 (by decide) 38 (by decide) (by decide) (by decide)
  have e75 : ¬ (f 30 = f 35 ∧ f 35 = f 40) :=
    hf 30 (by decide) 35 (by decide) (by decide) (by decide)
  have e76 : ¬ (f 30 = f 38 ∧ f 38 = f 46) :=
    hf 30 (by decide) 38 (by decide) (by decide) (by decide)
  have e77 : ¬ (f 30 = f 39 ∧ f 39 = f 48) :=
    hf 30 (by decide) 39 (by decide) (by decide) (by decide)
  have e78 : ¬ (f 30 = f 40 ∧ f 40 = f 50) :=
    hf 30 (by decide) 40 (by decide) (by decide) (by decide)
  have e79 : ¬ (f 30 = f 46 ∧ f 46 = f 62) :=
    hf 30 (by decide) 46 (by decide) (by decide) (by decide)
  have e81 : ¬ (f 32 = f 35 ∧ f 35 = f 38) :=
    hf 32 (by decide) 35 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 32 = f 40 ∧ f 40 = f 48) :=
    hf 32 (by decide) 40 (by decide) (by decide) (by decide)
  have e86 : ¬ (f 35 = f 39 ∧ f 39 = f 43) :=
    hf 35 (by decide) 39 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 35 = f 50 ∧ f 50 = f 65) :=
    hf 35 (by decide) 50 (by decide) (by decide) (by decide)
  have e90 : ¬ (f 36 = f 38 ∧ f 38 = f 40) :=
    hf 36 (by decide) 38 (by decide) (by decide) (by decide)
  have e91 : ¬ (f 36 = f 43 ∧ f 43 = f 50) :=
    hf 36 (by decide) 43 (by decide) (by decide) (by decide)
  have e94 : ¬ (f 38 = f 39 ∧ f 39 = f 40) :=
    hf 38 (by decide) 39 (by decide) (by decide) (by decide)
  have e95 : ¬ (f 38 = f 43 ∧ f 43 = f 48) :=
    hf 38 (by decide) 43 (by decide) (by decide) (by decide)
  have e97 : ¬ (f 38 = f 50 ∧ f 50 = f 62) :=
    hf 38 (by decide) 50 (by decide) (by decide) (by decide)
  have e99 : ¬ (f 40 = f 43 ∧ f 43 = f 46) :=
    hf 40 (by decide) 43 (by decide) (by decide) (by decide)
  have e104 : ¬ (f 46 = f 48 ∧ f 48 = f 50) :=
    hf 46 (by decide) 48 (by decide) (by decide) (by decide)
  have e113 : ¬ (f 59 = f 62 ∧ f 62 = f 65) :=
    hf 59 (by decide) 62 (by decide) (by decide) (by decide)
  rcases colors2 (f 38) with h1 | h2
  ·
    have h3 : f 36 = 1 := (colors2 _).resolve_left (forbid0 e90 h1 h0)
    have h4 : f 39 = 1 := (colors2 _).resolve_left (forbid1 e94 h1 h0)
    rcases colors2 (f 43) with h5 | h6
    ·
      have h7 : f 48 = 1 := (colors2 _).resolve_left (forbid2 e95 h1 h5)
      have h8 : f 46 = 1 := (colors2 _).resolve_left (forbid2 e99 h0 h5)
      have h9 : f 30 = 0 := (colors2 _).resolve_right (forbid0 e77 h4 h7)
      have h10 : f 50 = 0 := (colors2 _).resolve_right (forbid2 e104 h8 h7)
      exact e78 ⟨h9.trans h0.symm, h0.trans h10.symm⟩
    ·
      have h15 : f 35 = 0 := (colors2 _).resolve_right (forbid0 e86 h4 h6)
      have h16 : f 50 = 0 := (colors2 _).resolve_right (forbid2 e91 h3 h6)
      have h17 : f 30 = 1 := (colors2 _).resolve_left (forbid0 e75 h15 h0)
      have h19 : f 65 = 1 := (colors2 _).resolve_left (forbid2 e87 h15 h16)
      have h20 : f 62 = 1 := (colors2 _).resolve_left (forbid2 e97 h1 h16)
      have h21 : f 17 = 0 := (colors2 _).resolve_right (forbid0 e61 h17 h6)
      have h25 : f 59 = 0 := (colors2 _).resolve_right (forbid0 e113 h20 h19)
      exact e62 ⟨h21.trans h1.symm, h1.trans h25.symm⟩
  ·
    rcases colors2 (f 30) with h29 | h30
    ·
      have h31 : f 35 = 1 := (colors2 _).resolve_left (forbid1 e75 h29 h0)
      have h32 : f 50 = 1 := (colors2 _).resolve_left (forbid2 e78 h29 h0)
      have h33 : f 32 = 0 := (colors2 _).resolve_right (forbid0 e81 h31 h2)
      have h35 : f 62 = 0 := (colors2 _).resolve_right (forbid2 e97 h2 h32)
      have h38 : f 48 = 1 := (colors2 _).resolve_left (forbid2 e84 h33 h0)
      have h42 : f 46 = 1 := (colors2 _).resolve_left (forbid1 e79 h29 h35)
      exact e104 ⟨h42.trans h38.symm, h38.trans h32.symm⟩
    ·
      have h50 : f 46 = 0 := (colors2 _).resolve_right (forbid2 e76 h30 h2)
      have h51 : f 43 = 1 := (colors2 _).resolve_left (forbid1 e99 h0 h50)
      have h53 : f 48 = 0 := (colors2 _).resolve_right (forbid2 e95 h2 h51)
      have h56 : f 50 = 1 := (colors2 _).resolve_left (forbid2 e104 h50 h53)
      have h60 : f 10 = 0 := (colors2 _).resolve_right (forbid0 e50 h30 h56)
      have h61 : f 36 = 0 := (colors2 _).resolve_right (forbid0 e91 h51 h56)
      have h62 : f 62 = 0 := (colors2 _).resolve_right (forbid2 e97 h2 h56)
      exact e51 ⟨h60.trans h61.symm, h61.trans h62.symm⟩

theorem chromatic83 : Exact support83 3 :=
  exact_succ (k := 2) upper83 lower83
theorem first_class_size83 : (support83.filter (fun x => coloring83 x = 0)).card = 19 := by decide

#print axioms chromatic83
#print axioms first_class_size83

def support84 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 14, 16, 18, 19, 21, 22, 29, 32, 34, 37, 38, 41, 43, 44, 46, 48, 49, 56, 62, 63, 65, 66, 67, 71, 73, 74, 77, 78, 79, 81, 82, 84] : List ℕ).toFinset

def coloring84 (x : ℕ) : Fin 3 :=
  if (0x10c08a4002122120450162 : ℕ).testBit x then 0 else
  if (0x26048001404400204200 : ℕ).testBit x then 1 else 2

theorem upper84 : Colorable support84 3 :=
  Or.inr ⟨coloring84, by decide⟩

theorem lower84 : ¬ Colorable support84 2 := by
  apply noTwo_of_fixed 46 (by decide)
  intro f hf h0
  have e14 : ¬ (f 2 = f 29 ∧ f 29 = f 56) :=
    hf 2 (by decide) 29 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 2 = f 34 ∧ f 34 = f 66) :=
    hf 2 (by decide) 34 (by decide) (by decide) (by decide)
  have e21 : ¬ (f 3 = f 22 ∧ f 22 = f 41) :=
    hf 3 (by decide) 22 (by decide) (by decide) (by decide)
  have e24 : ¬ (f 3 = f 38 ∧ f 38 = f 73) :=
    hf 3 (by decide) 38 (by decide) (by decide) (by decide)
  have e50 : ¬ (f 14 = f 16 ∧ f 16 = f 18) :=
    hf 14 (by decide) 16 (by decide) (by decide) (by decide)
  have e51 : ¬ (f 14 = f 18 ∧ f 18 = f 22) :=
    hf 14 (by decide) 18 (by decide) (by decide) (by decide)
  have e52 : ¬ (f 14 = f 29 ∧ f 29 = f 44) :=
    hf 14 (by decide) 29 (by decide) (by decide) (by decide)
  have e54 : ¬ (f 14 = f 44 ∧ f 44 = f 74) :=
    hf 14 (by decide) 44 (by decide) (by decide) (by decide)
  have e55 : ¬ (f 14 = f 46 ∧ f 46 = f 78) :=
    hf 14 (by decide) 46 (by decide) (by decide) (by decide)
  have e56 : ¬ (f 14 = f 48 ∧ f 48 = f 82) :=
    hf 14 (by decide) 48 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 16 = f 32 ∧ f 32 = f 48) :=
    hf 16 (by decide) 32 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 18 = f 32 ∧ f 32 = f 46) :=
    hf 18 (by decide) 32 (by decide) (by decide) (by decide)
  have e64 : ¬ (f 18 = f 46 ∧ f 46 = f 74) :=
    hf 18 (by decide) 46 (by decide) (by decide) (by decide)
  have e65 : ¬ (f 18 = f 48 ∧ f 48 = f 78) :=
    hf 18 (by decide) 48 (by decide) (by decide) (by decide)
  have e78 : ¬ (f 22 = f 34 ∧ f 34 = f 46) :=
    hf 22 (by decide) 34 (by decide) (by decide) (by decide)
  have e79 : ¬ (f 22 = f 44 ∧ f 44 = f 66) :=
    hf 22 (by decide) 44 (by decide) (by decide) (by decide)
  have e80 : ¬ (f 22 = f 48 ∧ f 48 = f 74) :=
    hf 22 (by decide) 48 (by decide) (by decide) (by decide)
  have e81 : ¬ (f 29 = f 46 ∧ f 46 = f 63) :=
    hf 29 (by decide) 46 (by decide) (by decide) (by decide)
  have e86 : ¬ (f 34 = f 41 ∧ f 41 = f 48) :=
    hf 34 (by decide) 41 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 34 = f 48 ∧ f 48 = f 62) :=
    hf 34 (by decide) 48 (by decide) (by decide) (by decide)
  have e88 : ¬ (f 34 = f 56 ∧ f 56 = f 78) :=
    hf 34 (by decide) 56 (by decide) (by decide) (by decide)
  have e90 : ¬ (f 38 = f 41 ∧ f 41 = f 44) :=
    hf 38 (by decide) 41 (by decide) (by decide) (by decide)
  have e96 : ¬ (f 44 = f 46 ∧ f 46 = f 48) :=
    hf 44 (by decide) 46 (by decide) (by decide) (by decide)
  have e97 : ¬ (f 44 = f 63 ∧ f 63 = f 82) :=
    hf 44 (by decide) 63 (by decide) (by decide) (by decide)
  have e98 : ¬ (f 46 = f 56 ∧ f 56 = f 66) :=
    hf 46 (by decide) 56 (by decide) (by decide) (by decide)
  have e99 : ¬ (f 46 = f 62 ∧ f 62 = f 78) :=
    hf 46 (by decide) 62 (by decide) (by decide) (by decide)
  have e101 : ¬ (f 48 = f 63 ∧ f 63 = f 78) :=
    hf 48 (by decide) 63 (by decide) (by decide) (by decide)
  have e103 : ¬ (f 48 = f 66 ∧ f 66 = f 84) :=
    hf 48 (by decide) 66 (by decide) (by decide) (by decide)
  have e109 : ¬ (f 62 = f 73 ∧ f 73 = f 84) :=
    hf 62 (by decide) 73 (by decide) (by decide) (by decide)
  have e116 : ¬ (f 66 = f 74 ∧ f 74 = f 82) :=
    hf 66 (by decide) 74 (by decide) (by decide) (by decide)
  have e121 : ¬ (f 74 = f 78 ∧ f 78 = f 82) :=
    hf 74 (by decide) 78 (by decide) (by decide) (by decide)
  rcases colors2 (f 78) with h1 | h2
  ·
    have h3 : f 14 = 1 := (colors2 _).resolve_left (forbid0 e55 h0 h1)
    have h4 : f 62 = 1 := (colors2 _).resolve_left (forbid1 e99 h0 h1)
    rcases colors2 (f 48) with h6 | h7
    ·
      have h8 : f 18 = 1 := (colors2 _).resolve_left (forbid0 e65 h6 h1)
      have h10 : f 44 = 1 := (colors2 _).resolve_left (forbid0 e96 h0 h6)
      have h13 : f 22 = 0 := (colors2 _).resolve_right (forbid2 e51 h3 h8)
      have h16 : f 74 = 0 := (colors2 _).resolve_right (forbid2 e54 h3 h10)
      exact e80 ⟨h13.trans h6.symm, h6.trans h16.symm⟩
    ·
      have h24 : f 82 = 0 := (colors2 _).resolve_right (forbid2 e56 h3 h7)
      have h25 : f 34 = 0 := (colors2 _).resolve_right (forbid0 e87 h7 h4)
      have h26 : f 74 = 1 := (colors2 _).resolve_left (forbid0 e121 h1 h24)
      have h27 : f 22 = 1 := (colors2 _).resolve_left (forbid0 e78 h25 h0)
      exact e80 ⟨h27.trans h7.symm, h7.trans h26.symm⟩
  ·
    rcases colors2 (f 48) with h30 | h31
    ·
      have h32 : f 44 = 1 := (colors2 _).resolve_left (forbid0 e96 h0 h30)
      rcases colors2 (f 34) with h33 | h34
      ·
        have h35 : f 22 = 1 := (colors2 _).resolve_left (forbid0 e78 h33 h0)
        have h36 : f 41 = 1 := (colors2 _).resolve_left (forbid1 e86 h33 h30)
        have h37 : f 62 = 1 := (colors2 _).resolve_left (forbid2 e87 h33 h30)
        have h38 : f 3 = 0 := (colors2 _).resolve_right (forbid0 e21 h35 h36)
        have h39 : f 66 = 0 := (colors2 _).resolve_right (forbid2 e79 h35 h32)
        have h40 : f 38 = 0 := (colors2 _).resolve_right (forbid0 e90 h36 h32)
        have h42 : f 73 = 1 := (colors2 _).resolve_left (forbid2 e24 h38 h40)
        have h45 : f 84 = 1 := (colors2 _).resolve_left (forbid2 e103 h30 h39)
        exact e109 ⟨h37.trans h42.symm, h42.trans h45.symm⟩
      ·
        have h51 : f 56 = 0 := (colors2 _).resolve_right (forbid1 e88 h34 h2)
        have h52 : f 66 = 1 := (colors2 _).resolve_left (forbid2 e98 h0 h51)
        have h53 : f 2 = 0 := (colors2 _).resolve_right (forbid0 e16 h34 h52)
        have h54 : f 22 = 0 := (colors2 _).resolve_right (forbid0 e79 h32 h52)
        have h55 : f 29 = 1 := (colors2 _).resolve_left (forbid1 e14 h53 h51)
        have h56 : f 74 = 1 := (colors2 _).resolve_left (forbid2 e80 h54 h30)
        have h57 : f 14 = 0 := (colors2 _).resolve_right (forbid0 e52 h55 h32)
        have h58 : f 82 = 0 := (colors2 _).resolve_right (forbid2 e116 h52 h56)
        exact e56 ⟨h57.trans h30.symm, h30.trans h58.symm⟩
    ·
      have h62 : f 18 = 0 := (colors2 _).resolve_right (forbid0 e65 h31 h2)
      have h63 : f 63 = 0 := (colors2 _).resolve_right (forbid1 e101 h31 h2)
      have h64 : f 32 = 1 := (colors2 _).resolve_left (forbid1 e62 h62 h0)
      have h65 : f 74 = 1 := (colors2 _).resolve_left (forbid2 e64 h62 h0)
      have h66 : f 29 = 1 := (colors2 _).resolve_left (forbid0 e81 h0 h63)
      have h67 : f 16 = 0 := (colors2 _).resolve_right (forbid0 e59 h64 h31)
      have h69 : f 82 = 0 := (colors2 _).resolve_right (forbid2 e121 h65 h2)
      have h71 : f 14 = 1 := (colors2 _).resolve_left (forbid0 e50 h67 h62)
      have h75 : f 44 = 1 := (colors2 _).resolve_left (forbid0 e97 h63 h69)
      exact e52 ⟨h71.trans h66.symm, h66.trans h75.symm⟩

theorem chromatic84 : Exact support84 3 :=
  exact_succ (k := 2) upper84 lower84
theorem first_class_size84 : (support84.filter (fun x => coloring84 x = 0)).card = 20 := by decide

#print axioms chromatic84
#print axioms first_class_size84

def support85 : Finset ℕ := ([1, 2, 3, 5, 6, 10, 12, 13, 15, 16, 17, 21, 22, 23, 26, 35, 38, 40, 41, 43, 45, 48, 49, 51, 52, 56, 62, 65, 66, 68, 69, 70, 75, 77, 78, 79, 83, 84, 85] : List ℕ).toFinset

def coloring85 (x : ℕ) : Fin 3 :=
  if (0x86836010900400482906c : ℕ).testBit x then 0 else
  if (0x4012290000212002 : ℕ).testBit x then 1 else 2

theorem upper85 : Colorable support85 3 :=
  Or.inr ⟨coloring85, by decide⟩

theorem lower85 : ¬ Colorable support85 2 := by
  apply noTwo_of_fixed 45 (by decide)
  intro f hf h0
  have e1 : ¬ (f 1 = f 3 ∧ f 3 = f 5) :=
    hf 1 (by decide) 3 (by decide) (by decide) (by decide)
  have e3 : ¬ (f 1 = f 21 ∧ f 21 = f 41) :=
    hf 1 (by decide) 21 (by decide) (by decide) (by decide)
  have e4 : ¬ (f 1 = f 22 ∧ f 22 = f 43) :=
    hf 1 (by decide) 22 (by decide) (by decide) (by decide)
  have e5 : ¬ (f 1 = f 23 ∧ f 23 = f 45) :=
    hf 1 (by decide) 23 (by decide) (by decide) (by decide)
  have e10 : ¬ (f 1 = f 43 ∧ f 43 = f 85) :=
    hf 1 (by decide) 43 (by decide) (by decide) (by decide)
  have e20 : ¬ (f 3 = f 22 ∧ f 22 = f 41) :=
    hf 3 (by decide) 22 (by decide) (by decide) (by decide)
  have e21 : ¬ (f 3 = f 23 ∧ f 23 = f 43) :=
    hf 3 (by decide) 23 (by decide) (by decide) (by decide)
  have e27 : ¬ (f 5 = f 13 ∧ f 13 = f 21) :=
    hf 5 (by decide) 13 (by decide) (by decide) (by decide)
  have e28 : ¬ (f 5 = f 23 ∧ f 23 = f 41) :=
    hf 5 (by decide) 23 (by decide) (by decide) (by decide)
  have e29 : ¬ (f 5 = f 35 ∧ f 35 = f 65) :=
    hf 5 (by decide) 35 (by decide) (by decide) (by decide)
  have e31 : ¬ (f 5 = f 41 ∧ f 41 = f 77) :=
    hf 5 (by decide) 41 (by decide) (by decide) (by decide)
  have e32 : ¬ (f 5 = f 45 ∧ f 45 = f 85) :=
    hf 5 (by decide) 45 (by decide) (by decide) (by decide)
  have e50 : ¬ (f 13 = f 41 ∧ f 41 = f 69) :=
    hf 13 (by decide) 41 (by decide) (by decide) (by decide)
  have e51 : ¬ (f 13 = f 45 ∧ f 45 = f 77) :=
    hf 13 (by decide) 45 (by decide) (by decide) (by decide)
  have e66 : ¬ (f 21 = f 22 ∧ f 22 = f 23) :=
    hf 21 (by decide) 22 (by decide) (by decide) (by decide)
  have e67 : ¬ (f 21 = f 35 ∧ f 35 = f 49) :=
    hf 21 (by decide) 35 (by decide) (by decide) (by decide)
  have e68 : ¬ (f 21 = f 43 ∧ f 43 = f 65) :=
    hf 21 (by decide) 43 (by decide) (by decide) (by decide)
  have e69 : ¬ (f 21 = f 45 ∧ f 45 = f 69) :=
    hf 21 (by decide) 45 (by decide) (by decide) (by decide)
  have e71 : ¬ (f 21 = f 49 ∧ f 49 = f 77) :=
    hf 21 (by decide) 49 (by decide) (by decide) (by decide)
  have e91 : ¬ (f 41 = f 43 ∧ f 43 = f 45) :=
    hf 41 (by decide) 43 (by decide) (by decide) (by decide)
  have e92 : ¬ (f 41 = f 45 ∧ f 45 = f 49) :=
    hf 41 (by decide) 45 (by decide) (by decide) (by decide)
  rcases colors2 (f 41) with h1 | h2
  ·
    have h3 : f 43 = 1 := (colors2 _).resolve_left (forbid1 e91 h1 h0)
    have h4 : f 49 = 1 := (colors2 _).resolve_left (forbid2 e92 h1 h0)
    rcases colors2 (f 21) with h5 | h6
    ·
      have h7 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e3 h5 h1)
      have h9 : f 22 = 0 := (colors2 _).resolve_right (forbid1 e4 h7 h3)
      have h11 : f 85 = 0 := (colors2 _).resolve_right (forbid2 e10 h7 h3)
      have h14 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e20 h9 h1)
      have h23 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e32 h0 h11)
      exact e1 ⟨h7.trans h14.symm, h14.trans h23.symm⟩
    ·
      have h28 : f 35 = 0 := (colors2 _).resolve_right (forbid1 e67 h6 h4)
      have h29 : f 65 = 0 := (colors2 _).resolve_right (forbid2 e68 h6 h3)
      have h30 : f 77 = 0 := (colors2 _).resolve_right (forbid2 e71 h6 h4)
      have h31 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e29 h28 h29)
      have h37 : f 13 = 1 := (colors2 _).resolve_left (forbid0 e51 h0 h30)
      exact e27 ⟨h31.trans h37.symm, h37.trans h6.symm⟩
  ·
    rcases colors2 (f 21) with h38 | h39
    ·
      have h40 : f 69 = 1 := (colors2 _).resolve_left (forbid2 e69 h38 h0)
      have h41 : f 13 = 0 := (colors2 _).resolve_right (forbid0 e50 h2 h40)
      have h42 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e27 h41 h38)
      have h44 : f 77 = 1 := (colors2 _).resolve_left (forbid2 e51 h41 h0)
      exact e31 ⟨h42.trans h2.symm, h2.trans h44.symm⟩
    ·
      have h46 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e3 h39 h2)
      have h47 : f 23 = 1 := (colors2 _).resolve_left (forbid1 e5 h46 h0)
      have h48 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e28 h47 h2)
      have h49 : f 22 = 0 := (colors2 _).resolve_right (forbid1 e66 h39 h47)
      have h50 : f 3 = 1 := (colors2 _).resolve_left (forbid1 e1 h46 h48)
      have h52 : f 43 = 1 := (colors2 _).resolve_left (forbid2 e4 h46 h49)
      exact e21 ⟨h50.trans h47.symm, h47.trans h52.symm⟩

theorem chromatic85 : Exact support85 3 :=
  exact_succ (k := 2) upper85 lower85
theorem first_class_size85 : (support85.filter (fun x => coloring85 x = 0)).card = 21 := by decide

#print axioms chromatic85
#print axioms first_class_size85

def support86 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 16, 17, 18, 20, 21, 28, 30, 31, 36, 37, 41, 43, 47, 48, 50, 52, 59, 60, 62, 64, 65, 67, 69, 75, 76, 77, 79, 80, 84, 85, 86] : List ℕ).toFinset

def coloring86 (x : ℕ) : Fin 3 :=
  if (0x50b00b1800000050330328 : ℕ).testBit x then 0 else
  if (0x2100004005880080000404 : ℕ).testBit x then 1 else 2

theorem upper86 : Colorable support86 3 :=
  Or.inr ⟨coloring86, by decide⟩

theorem lower86 : ¬ Colorable support86 2 := by
  apply noTwo_of_fixed 41 (by decide)
  intro f hf h0
  have e0 : ¬ (f 1 = f 2 ∧ f 2 = f 3) :=
    hf 1 (by decide) 2 (by decide) (by decide) (by decide)
  have e4 : ¬ (f 1 = f 16 ∧ f 16 = f 31) :=
    hf 1 (by decide) 16 (by decide) (by decide) (by decide)
  have e5 : ¬ (f 1 = f 21 ∧ f 21 = f 41) :=
    hf 1 (by decide) 21 (by decide) (by decide) (by decide)
  have e6 : ¬ (f 1 = f 30 ∧ f 30 = f 59) :=
    hf 1 (by decide) 30 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 1 = f 43 ∧ f 43 = f 85) :=
    hf 1 (by decide) 43 (by decide) (by decide) (by decide)
  have e10 : ¬ (f 2 = f 9 ∧ f 9 = f 16) :=
    hf 2 (by decide) 9 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 3 = f 6 ∧ f 6 = f 9) :=
    hf 3 (by decide) 6 (by decide) (by decide) (by decide)
  have e19 : ¬ (f 3 = f 20 ∧ f 20 = f 37) :=
    hf 3 (by decide) 20 (by decide) (by decide) (by decide)
  have e20 : ¬ (f 3 = f 31 ∧ f 31 = f 59) :=
    hf 3 (by decide) 31 (by decide) (by decide) (by decide)
  have e21 : ¬ (f 3 = f 36 ∧ f 36 = f 69) :=
    hf 3 (by decide) 36 (by decide) (by decide) (by decide)
  have e22 : ¬ (f 3 = f 41 ∧ f 41 = f 79) :=
    hf 3 (by decide) 41 (by decide) (by decide) (by decide)
  have e30 : ¬ (f 6 = f 18 ∧ f 18 = f 30) :=
    hf 6 (by decide) 18 (by decide) (by decide) (by decide)
  have e31 : ¬ (f 6 = f 21 ∧ f 21 = f 36) :=
    hf 6 (by decide) 21 (by decide) (by decide) (by decide)
  have e32 : ¬ (f 6 = f 28 ∧ f 28 = f 50) :=
    hf 6 (by decide) 28 (by decide) (by decide) (by decide)
  have e33 : ¬ (f 6 = f 41 ∧ f 41 = f 76) :=
    hf 6 (by decide) 41 (by decide) (by decide) (by decide)
  have e34 : ¬ (f 6 = f 43 ∧ f 43 = f 80) :=
    hf 6 (by decide) 43 (by decide) (by decide) (by decide)
  have e36 : ¬ (f 8 = f 18 ∧ f 18 = f 28) :=
    hf 8 (by decide) 18 (by decide) (by decide) (by decide)
  have e40 : ¬ (f 8 = f 47 ∧ f 47 = f 86) :=
    hf 8 (by decide) 47 (by decide) (by decide) (by decide)
  have e41 : ¬ (f 9 = f 20 ∧ f 20 = f 31) :=
    hf 9 (by decide) 20 (by decide) (by decide) (by decide)
  have e42 : ¬ (f 9 = f 28 ∧ f 28 = f 47) :=
    hf 9 (by decide) 28 (by decide) (by decide) (by decide)
  have e46 : ¬ (f 10 = f 20 ∧ f 20 = f 30) :=
    hf 10 (by decide) 20 (by decide) (by decide) (by decide)
  have e49 : ¬ (f 10 = f 36 ∧ f 36 = f 62) :=
    hf 10 (by decide) 36 (by decide) (by decide) (by decide)
  have e51 : ¬ (f 10 = f 43 ∧ f 43 = f 76) :=
    hf 10 (by decide) 43 (by decide) (by decide) (by decide)
  have e66 : ¬ (f 20 = f 28 ∧ f 28 = f 36) :=
    hf 20 (by decide) 28 (by decide) (by decide) (by decide)
  have e67 : ¬ (f 20 = f 36 ∧ f 36 = f 52) :=
    hf 20 (by decide) 36 (by decide) (by decide) (by decide)
  have e68 : ¬ (f 20 = f 41 ∧ f 41 = f 62) :=
    hf 20 (by decide) 41 (by decide) (by decide) (by decide)
  have e72 : ¬ (f 21 = f 31 ∧ f 31 = f 41) :=
    hf 21 (by decide) 31 (by decide) (by decide) (by decide)
  have e75 : ¬ (f 21 = f 50 ∧ f 50 = f 79) :=
    hf 21 (by decide) 50 (by decide) (by decide) (by decide)
  have e77 : ¬ (f 30 = f 41 ∧ f 41 = f 52) :=
    hf 30 (by decide) 41 (by decide) (by decide) (by decide)
  have e79 : ¬ (f 31 = f 36 ∧ f 36 = f 41) :=
    hf 31 (by decide) 36 (by decide) (by decide) (by decide)
  have e80 : ¬ (f 31 = f 37 ∧ f 37 = f 43) :=
    hf 31 (by decide) 37 (by decide) (by decide) (by decide)
  have e82 : ¬ (f 31 = f 50 ∧ f 50 = f 69) :=
    hf 31 (by decide) 50 (by decide) (by decide) (by decide)
  have e83 : ¬ (f 36 = f 43 ∧ f 43 = f 50) :=
    hf 36 (by decide) 43 (by decide) (by decide) (by decide)
  have e85 : ¬ (f 36 = f 50 ∧ f 50 = f 64) :=
    hf 36 (by decide) 50 (by decide) (by decide) (by decide)
  have e89 : ¬ (f 41 = f 50 ∧ f 50 = f 59) :=
    hf 41 (by decide) 50 (by decide) (by decide) (by decide)
  have e94 : ¬ (f 43 = f 64 ∧ f 64 = f 85) :=
    hf 43 (by decide) 64 (by decide) (by decide) (by decide)
  have e100 : ¬ (f 50 = f 65 ∧ f 65 = f 80) :=
    hf 50 (by decide) 65 (by decide) (by decide) (by decide)
  have e103 : ¬ (f 52 = f 69 ∧ f 69 = f 86) :=
    hf 52 (by decide) 69 (by decide) (by decide) (by decide)
  have e104 : ¬ (f 59 = f 62 ∧ f 62 = f 65) :=
    hf 59 (by decide) 62 (by decide) (by decide) (by decide)
  have e105 : ¬ (f 59 = f 64 ∧ f 64 = f 69) :=
    hf 59 (by decide) 64 (by decide) (by decide) (by decide)
  have e107 : ¬ (f 59 = f 69 ∧ f 69 = f 79) :=
    hf 59 (by decide) 69 (by decide) (by decide) (by decide)
  have e109 : ¬ (f 62 = f 69 ∧ f 69 = f 76) :=
    hf 62 (by decide) 69 (by decide) (by decide) (by decide)
  have e111 : ¬ (f 65 = f 67 ∧ f 67 = f 69) :=
    hf 65 (by decide) 67 (by decide) (by decide) (by decide)
  have e113 : ¬ (f 67 = f 76 ∧ f 76 = f 85) :=
    hf 67 (by decide) 76 (by decide) (by decide) (by decide)
  rcases colors2 (f 31) with h1 | h2
  ·
    have h3 : f 21 = 1 := (colors2 _).resolve_left (forbid0 e72 h1 h0)
    have h4 : f 36 = 1 := (colors2 _).resolve_left (forbid1 e79 h1 h0)
    have h5 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e31 h3 h4)
    have h6 : f 76 = 1 := (colors2 _).resolve_left (forbid2 e33 h5 h0)
    rcases colors2 (f 50) with h7 | h8
    ·
      have h9 : f 28 = 1 := (colors2 _).resolve_left (forbid1 e32 h5 h7)
      have h10 : f 69 = 1 := (colors2 _).resolve_left (forbid2 e82 h1 h7)
      have h12 : f 20 = 0 := (colors2 _).resolve_right (forbid0 e66 h9 h4)
      have h17 : f 62 = 0 := (colors2 _).resolve_right (forbid0 e109 h10 h6)
      exact e68 ⟨h12.trans h0.symm, h0.trans h17.symm⟩
    ·
      have h20 : f 79 = 0 := (colors2 _).resolve_right (forbid2 e75 h3 h8)
      have h21 : f 43 = 0 := (colors2 _).resolve_right (forbid1 e83 h4 h8)
      have h22 : f 64 = 0 := (colors2 _).resolve_right (forbid2 e85 h4 h8)
      have h23 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e22 h0 h20)
      have h25 : f 80 = 1 := (colors2 _).resolve_left (forbid2 e34 h5 h21)
      have h27 : f 85 = 1 := (colors2 _).resolve_left (forbid2 e94 h21 h22)
      have h30 : f 69 = 0 := (colors2 _).resolve_right (forbid2 e21 h23 h4)
      have h33 : f 65 = 0 := (colors2 _).resolve_right (forbid1 e100 h8 h25)
      have h36 : f 67 = 0 := (colors2 _).resolve_right (forbid0 e113 h6 h27)
      exact e111 ⟨h33.trans h36.symm, h36.trans h30.symm⟩
  ·
    rcases colors2 (f 59) with h43 | h44
    ·
      have h45 : f 50 = 1 := (colors2 _).resolve_left (forbid1 e89 h0 h43)
      have h47 : f 69 = 0 := (colors2 _).resolve_right (forbid2 e82 h2 h45)
      have h48 : f 64 = 1 := (colors2 _).resolve_left (forbid1 e105 h43 h47)
      have h49 : f 79 = 1 := (colors2 _).resolve_left (forbid2 e107 h43 h47)
      have h50 : f 36 = 0 := (colors2 _).resolve_right (forbid0 e85 h45 h48)
      have h51 : f 21 = 0 := (colors2 _).resolve_right (forbid0 e75 h45 h49)
      have h53 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e21 h50 h47)
      have h54 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e31 h51 h50)
      have h55 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e5 h51 h0)
      have h59 : f 2 = 0 := (colors2 _).resolve_right (forbid1 e0 h55 h53)
      have h61 : f 9 = 0 := (colors2 _).resolve_right (forbid2 e16 h53 h54)
      have h65 : f 16 = 0 := (colors2 _).resolve_right (forbid1 e4 h55 h2)
      exact e10 ⟨h59.trans h61.symm, h61.trans h65.symm⟩
    ·
      have h74 : f 3 = 0 := (colors2 _).resolve_right (forbid0 e20 h2 h44)
      have h75 : f 79 = 1 := (colors2 _).resolve_left (forbid2 e22 h74 h0)
      have h76 : f 69 = 0 := (colors2 _).resolve_right (forbid1 e107 h44 h75)
      have h77 : f 36 = 1 := (colors2 _).resolve_left (forbid1 e21 h74 h76)
      rcases colors2 (f 20) with h78 | h79
      ·
        have h80 : f 37 = 1 := (colors2 _).resolve_left (forbid2 e19 h74 h78)
        have h81 : f 62 = 1 := (colors2 _).resolve_left (forbid2 e68 h78 h0)
        have h82 : f 43 = 0 := (colors2 _).resolve_right (forbid2 e80 h2 h80)
        have h84 : f 10 = 0 := (colors2 _).resolve_right (forbid0 e49 h77 h81)
        have h85 : f 65 = 0 := (colors2 _).resolve_right (forbid2 e104 h44 h81)
        have h86 : f 76 = 1 := (colors2 _).resolve_left (forbid2 e51 h84 h82)
        have h90 : f 30 = 1 := (colors2 _).resolve_left (forbid2 e46 h84 h78)
        have h91 : f 67 = 1 := (colors2 _).resolve_left (forbid1 e111 h85 h76)
        have h92 : f 85 = 0 := (colors2 _).resolve_right (forbid2 e113 h91 h86)
        have h96 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e6 h90 h44)
        exact e7 ⟨h96.trans h82.symm, h82.trans h92.symm⟩
      ·
        have h99 : f 9 = 0 := (colors2 _).resolve_right (forbid0 e41 h79 h2)
        have h100 : f 28 = 0 := (colors2 _).resolve_right (forbid1 e66 h79 h77)
        have h101 : f 52 = 0 := (colors2 _).resolve_right (forbid2 e67 h79 h77)
        have h102 : f 6 = 1 := (colors2 _).resolve_left (forbid1 e16 h74 h99)
        have h103 : f 47 = 1 := (colors2 _).resolve_left (forbid2 e42 h99 h100)
        have h105 : f 30 = 1 := (colors2 _).resolve_left (forbid0 e77 h0 h101)
        have h106 : f 86 = 1 := (colors2 _).resolve_left (forbid2 e103 h101 h76)
        have h107 : f 18 = 0 := (colors2 _).resolve_right (forbid1 e30 h102 h105)
        have h109 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e40 h103 h106)
        exact e36 ⟨h109.trans h107.symm, h107.trans h100.symm⟩

theorem chromatic86 : Exact support86 3 :=
  exact_succ (k := 2) upper86 lower86
theorem first_class_size86 : (support86.filter (fun x => coloring86 x = 0)).card = 20 := by decide

#print axioms chromatic86
#print axioms first_class_size86

def support87 : Finset ℕ := ([1, 2, 3, 5, 6, 10, 12, 13, 15, 16, 17, 21, 22, 23, 26, 35, 38, 40, 41, 42, 47, 48, 49, 51, 52, 55, 65, 66, 67, 70, 71, 73, 74, 77, 79, 81, 82, 84, 86, 87] : List ℕ).toFinset

def coloring87 (x : ℕ) : Fin 3 :=
  if (0xd0068c0012000800c1a066 : ℕ).testBit x then 0 else
  if (0x80420001850000200008 : ℕ).testBit x then 1 else 2

theorem upper87 : Colorable support87 3 :=
  Or.inr ⟨coloring87, by decide⟩

theorem lower87 : ¬ Colorable support87 2 := by
  apply noTwo_of_fixed 47 (by decide)
  intro f hf h0
  have e1 : ¬ (f 1 = f 3 ∧ f 3 = f 5) :=
    hf 1 (by decide) 3 (by decide) (by decide) (by decide)
  have e2 : ¬ (f 1 = f 12 ∧ f 12 = f 23) :=
    hf 1 (by decide) 12 (by decide) (by decide) (by decide)
  have e3 : ¬ (f 1 = f 21 ∧ f 21 = f 41) :=
    hf 1 (by decide) 21 (by decide) (by decide) (by decide)
  have e14 : ¬ (f 3 = f 12 ∧ f 12 = f 21) :=
    hf 3 (by decide) 12 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 3 = f 13 ∧ f 13 = f 23) :=
    hf 3 (by decide) 13 (by decide) (by decide) (by decide)
  have e17 : ¬ (f 3 = f 26 ∧ f 26 = f 49) :=
    hf 3 (by decide) 26 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 3 = f 35 ∧ f 35 = f 67) :=
    hf 3 (by decide) 35 (by decide) (by decide) (by decide)
  have e21 : ¬ (f 3 = f 41 ∧ f 41 = f 79) :=
    hf 3 (by decide) 41 (by decide) (by decide) (by decide)
  have e24 : ¬ (f 5 = f 13 ∧ f 13 = f 21) :=
    hf 5 (by decide) 13 (by decide) (by decide) (by decide)
  have e25 : ¬ (f 5 = f 23 ∧ f 23 = f 41) :=
    hf 5 (by decide) 23 (by decide) (by decide) (by decide)
  have e26 : ¬ (f 5 = f 26 ∧ f 26 = f 47) :=
    hf 5 (by decide) 26 (by decide) (by decide) (by decide)
  have e54 : ¬ (f 13 = f 47 ∧ f 47 = f 81) :=
    hf 13 (by decide) 47 (by decide) (by decide) (by decide)
  have e56 : ¬ (f 15 = f 35 ∧ f 35 = f 55) :=
    hf 15 (by decide) 35 (by decide) (by decide) (by decide)
  have e58 : ¬ (f 15 = f 41 ∧ f 41 = f 67) :=
    hf 15 (by decide) 41 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 15 = f 47 ∧ f 47 = f 79) :=
    hf 15 (by decide) 47 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 15 = f 51 ∧ f 51 = f 87) :=
    hf 15 (by decide) 51 (by decide) (by decide) (by decide)
  have e73 : ¬ (f 21 = f 22 ∧ f 22 = f 23) :=
    hf 21 (by decide) 22 (by decide) (by decide) (by decide)
  have e74 : ¬ (f 21 = f 35 ∧ f 35 = f 49) :=
    hf 21 (by decide) 35 (by decide) (by decide) (by decide)
  have e75 : ¬ (f 21 = f 38 ∧ f 38 = f 55) :=
    hf 21 (by decide) 38 (by decide) (by decide) (by decide)
  have e78 : ¬ (f 21 = f 51 ∧ f 51 = f 81) :=
    hf 21 (by decide) 51 (by decide) (by decide) (by decide)
  have e79 : ¬ (f 22 = f 35 ∧ f 35 = f 48) :=
    hf 22 (by decide) 35 (by decide) (by decide) (by decide)
  have e82 : ¬ (f 23 = f 35 ∧ f 35 = f 47) :=
    hf 23 (by decide) 35 (by decide) (by decide) (by decide)
  have e83 : ¬ (f 23 = f 47 ∧ f 47 = f 71) :=
    hf 23 (by decide) 47 (by decide) (by decide) (by decide)
  have e90 : ¬ (f 35 = f 38 ∧ f 38 = f 41) :=
    hf 35 (by decide) 38 (by decide) (by decide) (by decide)
  have e91 : ¬ (f 35 = f 41 ∧ f 41 = f 47) :=
    hf 35 (by decide) 41 (by decide) (by decide) (by decide)
  have e92 : ¬ (f 35 = f 42 ∧ f 42 = f 49) :=
    hf 35 (by decide) 42 (by decide) (by decide) (by decide)
  have e93 : ¬ (f 35 = f 51 ∧ f 51 = f 67) :=
    hf 35 (by decide) 51 (by decide) (by decide) (by decide)
  have e98 : ¬ (f 41 = f 48 ∧ f 48 = f 55) :=
    hf 41 (by decide) 48 (by decide) (by decide) (by decide)
  have e99 : ¬ (f 42 = f 47 ∧ f 47 = f 52) :=
    hf 42 (by decide) 47 (by decide) (by decide) (by decide)
  have e101 : ¬ (f 47 = f 49 ∧ f 49 = f 51) :=
    hf 47 (by decide) 49 (by decide) (by decide) (by decide)
  have e102 : ¬ (f 47 = f 51 ∧ f 51 = f 55) :=
    hf 47 (by decide) 51 (by decide) (by decide) (by decide)
  have e103 : ¬ (f 47 = f 67 ∧ f 67 = f 87) :=
    hf 47 (by decide) 67 (by decide) (by decide) (by decide)
  have e107 : ¬ (f 49 = f 52 ∧ f 52 = f 55) :=
    hf 49 (by decide) 52 (by decide) (by decide) (by decide)
  have e113 : ¬ (f 55 = f 67 ∧ f 67 = f 79) :=
    hf 55 (by decide) 67 (by decide) (by decide) (by decide)
  have e126 : ¬ (f 71 = f 79 ∧ f 79 = f 87) :=
    hf 71 (by decide) 79 (by decide) (by decide) (by decide)
  rcases colors2 (f 23) with h1 | h2
  ·
    have h3 : f 35 = 1 := (colors2 _).resolve_left (forbid1 e82 h1 h0)
    have h4 : f 71 = 1 := (colors2 _).resolve_left (forbid2 e83 h1 h0)
    rcases colors2 (f 49) with h5 | h6
    ·
      have h8 : f 51 = 1 := (colors2 _).resolve_left (forbid2 e101 h0 h5)
      have h10 : f 67 = 0 := (colors2 _).resolve_right (forbid2 e93 h3 h8)
      have h12 : f 87 = 1 := (colors2 _).resolve_left (forbid2 e103 h0 h10)
      have h14 : f 15 = 0 := (colors2 _).resolve_right (forbid0 e61 h8 h12)
      have h16 : f 79 = 0 := (colors2 _).resolve_right (forbid1 e126 h4 h12)
      exact e59 ⟨h14.trans h0.symm, h0.trans h16.symm⟩
    ·
      have h24 : f 21 = 0 := (colors2 _).resolve_right (forbid0 e74 h3 h6)
      have h25 : f 42 = 0 := (colors2 _).resolve_right (forbid1 e92 h3 h6)
      have h26 : f 22 = 1 := (colors2 _).resolve_left (forbid1 e73 h24 h1)
      have h28 : f 52 = 1 := (colors2 _).resolve_left (forbid2 e99 h25 h0)
      have h29 : f 48 = 0 := (colors2 _).resolve_right (forbid2 e79 h26 h3)
      have h31 : f 55 = 0 := (colors2 _).resolve_right (forbid2 e107 h6 h28)
      have h32 : f 41 = 1 := (colors2 _).resolve_left (forbid0 e98 h29 h31)
      have h36 : f 38 = 1 := (colors2 _).resolve_left (forbid1 e75 h24 h31)
      exact e90 ⟨h3.trans h36.symm, h36.trans h32.symm⟩
  ·
    rcases colors2 (f 41) with h42 | h43
    ·
      have h44 : f 35 = 1 := (colors2 _).resolve_left (forbid0 e91 h42 h0)
      rcases colors2 (f 67) with h45 | h46
      ·
        have h47 : f 15 = 1 := (colors2 _).resolve_left (forbid0 e58 h42 h45)
        have h48 : f 87 = 1 := (colors2 _).resolve_left (forbid2 e103 h0 h45)
        have h49 : f 55 = 0 := (colors2 _).resolve_right (forbid2 e56 h47 h44)
        have h50 : f 51 = 0 := (colors2 _).resolve_right (forbid1 e61 h47 h48)
        exact e102 ⟨h0.trans h50.symm, h50.trans h49.symm⟩
      ·
        have h52 : f 3 = 0 := (colors2 _).resolve_right (forbid0 e18 h44 h46)
        have h53 : f 51 = 0 := (colors2 _).resolve_right (forbid1 e93 h44 h46)
        have h55 : f 79 = 1 := (colors2 _).resolve_left (forbid2 e21 h52 h42)
        have h57 : f 55 = 1 := (colors2 _).resolve_left (forbid2 e102 h0 h53)
        exact e113 ⟨h57.trans h46.symm, h46.trans h55.symm⟩
    ·
      have h60 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e25 h2 h43)
      have h61 : f 26 = 1 := (colors2 _).resolve_left (forbid1 e26 h60 h0)
      rcases colors2 (f 3) with h62 | h63
      ·
        have h64 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e1 h62 h60)
        have h65 : f 12 = 0 := (colors2 _).resolve_right (forbid1 e2 h64 h2)
        have h66 : f 21 = 0 := (colors2 _).resolve_right (forbid1 e3 h64 h43)
        exact e14 ⟨h62.trans h65.symm, h65.trans h66.symm⟩
      ·
        have h69 : f 13 = 0 := (colors2 _).resolve_right (forbid1 e15 h63 h2)
        have h71 : f 49 = 0 := (colors2 _).resolve_right (forbid2 e17 h63 h61)
        have h73 : f 21 = 1 := (colors2 _).resolve_left (forbid2 e24 h60 h69)
        have h74 : f 81 = 1 := (colors2 _).resolve_left (forbid2 e54 h69 h0)
        have h76 : f 51 = 1 := (colors2 _).resolve_left (forbid2 e101 h0 h71)
        exact e78 ⟨h73.trans h76.symm, h76.trans h74.symm⟩

theorem chromatic87 : Exact support87 3 :=
  exact_succ (k := 2) upper87 lower87
theorem first_class_size87 : (support87.filter (fun x => coloring87 x = 0)).card = 20 := by decide

#print axioms chromatic87
#print axioms first_class_size87

def support88 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 16, 18, 19, 22, 24, 31, 34, 36, 38, 39, 41, 42, 43, 47, 48, 49, 61, 63, 66, 67, 68, 72, 73, 75, 76, 77, 81, 83, 84, 86, 87, 88] : List ℕ).toFinset

def coloring88 (x : ℕ) : Fin 3 :=
  if (0x5a0b1000030200800d014c : ℕ).testBit x then 0 else
  if (0x18000040000089400000602 : ℕ).testBit x then 1 else 2

theorem upper88 : Colorable support88 3 :=
  Or.inr ⟨coloring88, by decide⟩

theorem lower88 : ¬ Colorable support88 2 := by
  apply noTwo_of_fixed 10 (by decide)
  intro f hf h0
  have e13 : ¬ (f 2 = f 5 ∧ f 5 = f 8) :=
    hf 2 (by decide) 5 (by decide) (by decide) (by decide)
  have e14 : ¬ (f 2 = f 6 ∧ f 6 = f 10) :=
    hf 2 (by decide) 6 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 2 = f 10 ∧ f 10 = f 18) :=
    hf 2 (by decide) 10 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 2 = f 19 ∧ f 19 = f 36) :=
    hf 2 (by decide) 19 (by decide) (by decide) (by decide)
  have e19 : ¬ (f 2 = f 22 ∧ f 22 = f 42) :=
    hf 2 (by decide) 22 (by decide) (by decide) (by decide)
  have e31 : ¬ (f 5 = f 24 ∧ f 24 = f 43) :=
    hf 5 (by decide) 24 (by decide) (by decide) (by decide)
  have e33 : ¬ (f 5 = f 36 ∧ f 36 = f 67) :=
    hf 5 (by decide) 36 (by decide) (by decide) (by decide)
  have e37 : ¬ (f 6 = f 8 ∧ f 8 = f 10) :=
    hf 6 (by decide) 8 (by decide) (by decide) (by decide)
  have e38 : ¬ (f 6 = f 22 ∧ f 22 = f 38) :=
    hf 6 (by decide) 22 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 6 = f 24 ∧ f 24 = f 42) :=
    hf 6 (by decide) 24 (by decide) (by decide) (by decide)
  have e45 : ¬ (f 8 = f 16 ∧ f 16 = f 24) :=
    hf 8 (by decide) 16 (by decide) (by decide) (by decide)
  have e46 : ¬ (f 8 = f 22 ∧ f 22 = f 36) :=
    hf 8 (by decide) 22 (by decide) (by decide) (by decide)
  have e47 : ¬ (f 8 = f 38 ∧ f 38 = f 68) :=
    hf 8 (by decide) 38 (by decide) (by decide) (by decide)
  have e58 : ¬ (f 10 = f 16 ∧ f 16 = f 22) :=
    hf 10 (by decide) 16 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 10 = f 22 ∧ f 22 = f 34) :=
    hf 10 (by decide) 22 (by decide) (by decide) (by decide)
  have e60 : ¬ (f 10 = f 24 ∧ f 24 = f 38) :=
    hf 10 (by decide) 24 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 10 = f 38 ∧ f 38 = f 66) :=
    hf 10 (by decide) 38 (by decide) (by decide) (by decide)
  have e63 : ¬ (f 10 = f 41 ∧ f 41 = f 72) :=
    hf 10 (by decide) 41 (by decide) (by decide) (by decide)
  have e66 : ¬ (f 10 = f 48 ∧ f 48 = f 86) :=
    hf 10 (by decide) 48 (by decide) (by decide) (by decide)
  have e70 : ¬ (f 16 = f 42 ∧ f 42 = f 68) :=
    hf 16 (by decide) 42 (by decide) (by decide) (by decide)
  have e72 : ¬ (f 18 = f 43 ∧ f 43 = f 68) :=
    hf 18 (by decide) 43 (by decide) (by decide) (by decide)
  have e79 : ¬ (f 19 = f 48 ∧ f 48 = f 77) :=
    hf 19 (by decide) 48 (by decide) (by decide) (by decide)
  have e83 : ¬ (f 24 = f 36 ∧ f 36 = f 48) :=
    hf 24 (by decide) 36 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 24 = f 48 ∧ f 48 = f 72) :=
    hf 24 (by decide) 48 (by decide) (by decide) (by decide)
  have e89 : ¬ (f 34 = f 36 ∧ f 36 = f 38) :=
    hf 34 (by decide) 36 (by decide) (by decide) (by decide)
  have e90 : ¬ (f 34 = f 38 ∧ f 38 = f 42) :=
    hf 34 (by decide) 38 (by decide) (by decide) (by decide)
  have e91 : ¬ (f 34 = f 41 ∧ f 41 = f 48) :=
    hf 34 (by decide) 41 (by decide) (by decide) (by decide)
  have e94 : ¬ (f 36 = f 42 ∧ f 42 = f 48) :=
    hf 36 (by decide) 42 (by decide) (by decide) (by decide)
  have e96 : ¬ (f 38 = f 43 ∧ f 43 = f 48) :=
    hf 38 (by decide) 43 (by decide) (by decide) (by decide)
  have e112 : ¬ (f 48 = f 68 ∧ f 68 = f 88) :=
    hf 48 (by decide) 68 (by decide) (by decide) (by decide)
  have e124 : ¬ (f 66 = f 67 ∧ f 67 = f 68) :=
    hf 66 (by decide) 67 (by decide) (by decide) (by decide)
  have e126 : ¬ (f 66 = f 76 ∧ f 76 = f 86) :=
    hf 66 (by decide) 76 (by decide) (by decide) (by decide)
  have e132 : ¬ (f 68 = f 76 ∧ f 76 = f 84) :=
    hf 68 (by decide) 76 (by decide) (by decide) (by decide)
  have e133 : ¬ (f 68 = f 77 ∧ f 77 = f 86) :=
    hf 68 (by decide) 77 (by decide) (by decide) (by decide)
  have e140 : ¬ (f 84 = f 86 ∧ f 86 = f 88) :=
    hf 84 (by decide) 86 (by decide) (by decide) (by decide)
  rcases colors2 (f 38) with h1 | h2
  ·
    have h3 : f 24 = 1 := (colors2 _).resolve_left (forbid1 e60 h0 h1)
    have h4 : f 66 = 1 := (colors2 _).resolve_left (forbid2 e61 h0 h1)
    rcases colors2 (f 48) with h5 | h6
    ·
      have h7 : f 86 = 1 := (colors2 _).resolve_left (forbid2 e66 h0 h5)
      have h8 : f 43 = 1 := (colors2 _).resolve_left (forbid1 e96 h1 h5)
      have h9 : f 76 = 0 := (colors2 _).resolve_right (forbid1 e126 h4 h7)
      have h10 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e31 h3 h8)
      rcases colors2 (f 68) with h11 | h12
      ·
        have h15 : f 88 = 1 := (colors2 _).resolve_left (forbid2 e112 h5 h11)
        have h17 : f 84 = 1 := (colors2 _).resolve_left (forbid2 e132 h11 h9)
        exact e140 ⟨h17.trans h7.symm, h7.trans h15.symm⟩
      ·
        have h24 : f 18 = 0 := (colors2 _).resolve_right (forbid0 e72 h8 h12)
        have h25 : f 67 = 0 := (colors2 _).resolve_right (forbid1 e124 h4 h12)
        have h26 : f 77 = 0 := (colors2 _).resolve_right (forbid1 e133 h12 h7)
        have h27 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e16 h0 h24)
        have h30 : f 36 = 1 := (colors2 _).resolve_left (forbid1 e33 h10 h25)
        have h35 : f 19 = 1 := (colors2 _).resolve_left (forbid0 e79 h5 h26)
        exact e18 ⟨h27.trans h35.symm, h35.trans h30.symm⟩
    ·
      have h38 : f 36 = 0 := (colors2 _).resolve_right (forbid1 e83 h3 h6)
      have h39 : f 72 = 0 := (colors2 _).resolve_right (forbid2 e84 h3 h6)
      have h41 : f 34 = 1 := (colors2 _).resolve_left (forbid0 e89 h38 h1)
      have h42 : f 41 = 1 := (colors2 _).resolve_left (forbid1 e63 h0 h39)
      exact e91 ⟨h41.trans h42.symm, h42.trans h6.symm⟩
  ·
    rcases colors2 (f 22) with h46 | h47
    ·
      have h48 : f 16 = 1 := (colors2 _).resolve_left (forbid1 e58 h0 h46)
      have h49 : f 34 = 1 := (colors2 _).resolve_left (forbid2 e59 h0 h46)
      have h50 : f 36 = 0 := (colors2 _).resolve_right (forbid1 e89 h49 h2)
      have h51 : f 42 = 0 := (colors2 _).resolve_right (forbid2 e90 h49 h2)
      have h52 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e46 h46 h50)
      have h54 : f 48 = 1 := (colors2 _).resolve_left (forbid2 e94 h50 h51)
      have h55 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e19 h46 h51)
      have h56 : f 5 = 0 := (colors2 _).resolve_right (forbid1 e13 h55 h52)
      have h57 : f 24 = 0 := (colors2 _).resolve_right (forbid2 e45 h52 h48)
      have h62 : f 43 = 0 := (colors2 _).resolve_right (forbid1 e96 h2 h54)
      exact e31 ⟨h56.trans h57.symm, h57.trans h62.symm⟩
    ·
      have h68 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e38 h47 h2)
      have h69 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e14 h68 h0)
      have h70 : f 8 = 1 := (colors2 _).resolve_left (forbid1 e37 h68 h0)
      have h72 : f 42 = 0 := (colors2 _).resolve_right (forbid2 e19 h69 h47)
      have h74 : f 68 = 0 := (colors2 _).resolve_right (forbid2 e47 h70 h2)
      have h76 : f 24 = 1 := (colors2 _).resolve_left (forbid1 e39 h68 h72)
      have h77 : f 16 = 1 := (colors2 _).resolve_left (forbid0 e70 h72 h74)
      exact e45 ⟨h70.trans h77.symm, h77.trans h76.symm⟩

theorem chromatic88 : Exact support88 3 :=
  exact_succ (k := 2) upper88 lower88
theorem first_class_size88 : (support88.filter (fun x => coloring88 x = 0)).card = 19 := by decide

#print axioms chromatic88
#print axioms first_class_size88

def support89 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 18, 19, 23, 25, 29, 36, 37, 38, 40, 41, 44, 45, 46, 50, 58, 60, 61, 64, 66, 68, 69, 73, 75, 76, 79, 80, 81, 85, 86, 88, 89] : List ℕ).toFinset

def coloring89 (x : ℕ) : Fin 3 :=
  if (0x341800530040060228c006c : ℕ).testBit x then 0 else
  if (0x2218100000530000008300 : ℕ).testBit x then 1 else 2

theorem upper89 : Colorable support89 3 :=
  Or.inr ⟨coloring89, by decide⟩

theorem lower89 : ¬ Colorable support89 2 := by
  apply noTwo_of_fixed 41 (by decide)
  intro f hf h0
  have e3 : ¬ (f 1 = f 8 ∧ f 8 = f 15) :=
    hf 1 (by decide) 8 (by decide) (by decide) (by decide)
  have e12 : ¬ (f 1 = f 45 ∧ f 45 = f 89) :=
    hf 1 (by decide) 45 (by decide) (by decide) (by decide)
  have e21 : ¬ (f 3 = f 6 ∧ f 6 = f 9) :=
    hf 3 (by decide) 6 (by decide) (by decide) (by decide)
  have e22 : ¬ (f 3 = f 9 ∧ f 9 = f 15) :=
    hf 3 (by decide) 9 (by decide) (by decide) (by decide)
  have e24 : ¬ (f 3 = f 38 ∧ f 38 = f 73) :=
    hf 3 (by decide) 38 (by decide) (by decide) (by decide)
  have e25 : ¬ (f 3 = f 41 ∧ f 41 = f 79) :=
    hf 3 (by decide) 41 (by decide) (by decide) (by decide)
  have e26 : ¬ (f 3 = f 44 ∧ f 44 = f 85) :=
    hf 3 (by decide) 44 (by decide) (by decide) (by decide)
  have e37 : ¬ (f 6 = f 25 ∧ f 25 = f 44) :=
    hf 6 (by decide) 25 (by decide) (by decide) (by decide)
  have e40 : ¬ (f 6 = f 41 ∧ f 41 = f 76) :=
    hf 6 (by decide) 41 (by decide) (by decide) (by decide)
  have e48 : ¬ (f 8 = f 44 ∧ f 44 = f 80) :=
    hf 8 (by decide) 44 (by decide) (by decide) (by decide)
  have e51 : ¬ (f 9 = f 25 ∧ f 25 = f 41) :=
    hf 9 (by decide) 25 (by decide) (by decide) (by decide)
  have e52 : ¬ (f 9 = f 41 ∧ f 41 = f 73) :=
    hf 9 (by decide) 41 (by decide) (by decide) (by decide)
  have e53 : ¬ (f 9 = f 44 ∧ f 44 = f 79) :=
    hf 9 (by decide) 44 (by decide) (by decide) (by decide)
  have e54 : ¬ (f 9 = f 45 ∧ f 45 = f 81) :=
    hf 9 (by decide) 45 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 15 = f 38 ∧ f 38 = f 61) :=
    hf 15 (by decide) 38 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 15 = f 44 ∧ f 44 = f 73) :=
    hf 15 (by decide) 44 (by decide) (by decide) (by decide)
  have e86 : ¬ (f 38 = f 41 ∧ f 41 = f 44) :=
    hf 38 (by decide) 41 (by decide) (by decide) (by decide)
  have e94 : ¬ (f 41 = f 60 ∧ f 60 = f 79) :=
    hf 41 (by decide) 60 (by decide) (by decide) (by decide)
  have e95 : ¬ (f 41 = f 61 ∧ f 61 = f 81) :=
    hf 41 (by decide) 61 (by decide) (by decide) (by decide)
  have e97 : ¬ (f 44 = f 60 ∧ f 60 = f 76) :=
    hf 44 (by decide) 60 (by decide) (by decide) (by decide)
  have e121 : ¬ (f 73 = f 76 ∧ f 76 = f 79) :=
    hf 73 (by decide) 76 (by decide) (by decide) (by decide)
  have e122 : ¬ (f 73 = f 79 ∧ f 79 = f 85) :=
    hf 73 (by decide) 79 (by decide) (by decide) (by decide)
  have e126 : ¬ (f 79 = f 80 ∧ f 80 = f 81) :=
    hf 79 (by decide) 80 (by decide) (by decide) (by decide)
  have e127 : ¬ (f 81 = f 85 ∧ f 85 = f 89) :=
    hf 81 (by decide) 85 (by decide) (by decide) (by decide)
  rcases colors2 (f 9) with h1 | h2
  ·
    have h3 : f 25 = 1 := (colors2 _).resolve_left (forbid1 e51 h1 h0)
    have h4 : f 73 = 1 := (colors2 _).resolve_left (forbid2 e52 h1 h0)
    rcases colors2 (f 44) with h5 | h6
    ·
      have h7 : f 79 = 1 := (colors2 _).resolve_left (forbid2 e53 h1 h5)
      have h8 : f 38 = 1 := (colors2 _).resolve_left (forbid0 e86 h0 h5)
      have h10 : f 85 = 0 := (colors2 _).resolve_right (forbid2 e122 h4 h7)
      have h11 : f 3 = 0 := (colors2 _).resolve_right (forbid0 e24 h8 h4)
      exact e26 ⟨h11.trans h5.symm, h5.trans h10.symm⟩
    ·
      have h14 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e37 h3 h6)
      have h17 : f 76 = 1 := (colors2 _).resolve_left (forbid2 e40 h14 h0)
      have h20 : f 60 = 0 := (colors2 _).resolve_right (forbid1 e97 h6 h17)
      have h21 : f 79 = 0 := (colors2 _).resolve_right (forbid2 e121 h4 h17)
      exact e94 ⟨h0.trans h20.symm, h20.trans h21.symm⟩
  ·
    rcases colors2 (f 44) with h24 | h25
    ·
      have h26 : f 38 = 1 := (colors2 _).resolve_left (forbid0 e86 h0 h24)
      rcases colors2 (f 3) with h27 | h28
      ·
        have h29 : f 79 = 1 := (colors2 _).resolve_left (forbid2 e25 h27 h0)
        have h30 : f 85 = 1 := (colors2 _).resolve_left (forbid2 e26 h27 h24)
        have h31 : f 73 = 0 := (colors2 _).resolve_right (forbid0 e122 h29 h30)
        have h32 : f 15 = 1 := (colors2 _).resolve_left (forbid0 e62 h24 h31)
        have h33 : f 61 = 0 := (colors2 _).resolve_right (forbid2 e61 h32 h26)
        have h35 : f 81 = 1 := (colors2 _).resolve_left (forbid2 e95 h0 h33)
        have h36 : f 45 = 0 := (colors2 _).resolve_right (forbid1 e54 h2 h35)
        have h37 : f 80 = 0 := (colors2 _).resolve_right (forbid1 e126 h29 h35)
        have h38 : f 89 = 0 := (colors2 _).resolve_right (forbid2 e127 h35 h30)
        have h39 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e12 h36 h38)
        have h46 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e48 h24 h37)
        exact e3 ⟨h39.trans h46.symm, h46.trans h32.symm⟩
      ·
        have h51 : f 15 = 0 := (colors2 _).resolve_right (forbid2 e22 h28 h2)
        have h52 : f 73 = 0 := (colors2 _).resolve_right (forbid2 e24 h28 h26)
        exact e62 ⟨h51.trans h24.symm, h24.trans h52.symm⟩
    ·
      have h55 : f 79 = 0 := (colors2 _).resolve_right (forbid2 e53 h2 h25)
      have h56 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e25 h0 h55)
      have h57 : f 60 = 1 := (colors2 _).resolve_left (forbid1 e94 h0 h55)
      have h58 : f 6 = 0 := (colors2 _).resolve_right (forbid1 e21 h56 h2)
      have h61 : f 76 = 0 := (colors2 _).resolve_right (forbid2 e97 h25 h57)
      exact e40 ⟨h58.trans h0.symm, h0.trans h61.symm⟩

theorem chromatic89 : Exact support89 3 :=
  exact_succ (k := 2) upper89 lower89
theorem first_class_size89 : (support89.filter (fun x => coloring89 x = 0)).card = 21 := by decide

#print axioms chromatic89
#print axioms first_class_size89

def support90 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 16, 17, 19, 30, 34, 35, 37, 38, 39, 43, 45, 46, 48, 50, 63, 64, 66, 67, 68, 72, 74, 75, 77, 78, 79, 83, 85, 86, 88, 89, 90] : List ℕ).toFinset

def coloring90 (x : ℕ) : Fin 3 :=
  if (0x360cc000004086c000b0660 : ℕ).testBit x then 0 else
  if (0x40821148000000040008006 : ℕ).testBit x then 1 else 2

theorem upper90 : Colorable support90 3 :=
  Or.inr ⟨coloring90, by decide⟩

theorem lower90 : ¬ Colorable support90 2 := by
  apply noTwo_of_fixed 68 (by decide)
  intro f hf h0
  have e3 : ¬ (f 1 = f 8 ∧ f 8 = f 15) :=
    hf 1 (by decide) 8 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 1 = f 34 ∧ f 34 = f 67) :=
    hf 1 (by decide) 34 (by decide) (by decide) (by decide)
  have e11 : ¬ (f 1 = f 45 ∧ f 45 = f 89) :=
    hf 1 (by decide) 45 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 8 = f 43 ∧ f 43 = f 78) :=
    hf 8 (by decide) 43 (by decide) (by decide) (by decide)
  have e56 : ¬ (f 15 = f 30 ∧ f 30 = f 45) :=
    hf 15 (by decide) 30 (by decide) (by decide) (by decide)
  have e71 : ¬ (f 30 = f 48 ∧ f 48 = f 66) :=
    hf 30 (by decide) 48 (by decide) (by decide) (by decide)
  have e72 : ¬ (f 34 = f 50 ∧ f 50 = f 66) :=
    hf 34 (by decide) 50 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 43 = f 66 ∧ f 66 = f 89) :=
    hf 43 (by decide) 66 (by decide) (by decide) (by decide)
  have e88 : ¬ (f 46 = f 66 ∧ f 66 = f 86) :=
    hf 46 (by decide) 66 (by decide) (by decide) (by decide)
  have e90 : ¬ (f 46 = f 68 ∧ f 68 = f 90) :=
    hf 46 (by decide) 68 (by decide) (by decide) (by decide)
  have e92 : ¬ (f 48 = f 67 ∧ f 67 = f 86) :=
    hf 48 (by decide) 67 (by decide) (by decide) (by decide)
  have e94 : ¬ (f 50 = f 64 ∧ f 64 = f 78) :=
    hf 50 (by decide) 64 (by decide) (by decide) (by decide)
  have e95 : ¬ (f 50 = f 68 ∧ f 68 = f 86) :=
    hf 50 (by decide) 68 (by decide) (by decide) (by decide)
  have e97 : ¬ (f 64 = f 66 ∧ f 66 = f 68) :=
    hf 64 (by decide) 66 (by decide) (by decide) (by decide)
  have e98 : ¬ (f 64 = f 68 ∧ f 68 = f 72) :=
    hf 64 (by decide) 68 (by decide) (by decide) (by decide)
  have e101 : ¬ (f 66 = f 67 ∧ f 67 = f 68) :=
    hf 66 (by decide) 67 (by decide) (by decide) (by decide)
  have e102 : ¬ (f 66 = f 72 ∧ f 72 = f 78) :=
    hf 66 (by decide) 72 (by decide) (by decide) (by decide)
  have e103 : ¬ (f 66 = f 77 ∧ f 77 = f 88) :=
    hf 66 (by decide) 77 (by decide) (by decide) (by decide)
  have e104 : ¬ (f 66 = f 78 ∧ f 78 = f 90) :=
    hf 66 (by decide) 78 (by decide) (by decide) (by decide)
  have e105 : ¬ (f 67 = f 72 ∧ f 72 = f 77) :=
    hf 67 (by decide) 72 (by decide) (by decide) (by decide)
  have e107 : ¬ (f 67 = f 78 ∧ f 78 = f 89) :=
    hf 67 (by decide) 78 (by decide) (by decide) (by decide)
  have e108 : ¬ (f 68 = f 77 ∧ f 77 = f 86) :=
    hf 68 (by decide) 77 (by decide) (by decide) (by decide)
  have e109 : ¬ (f 68 = f 78 ∧ f 78 = f 88) :=
    hf 68 (by decide) 78 (by decide) (by decide) (by decide)
  have e119 : ¬ (f 86 = f 88 ∧ f 88 = f 90) :=
    hf 86 (by decide) 88 (by decide) (by decide) (by decide)
  rcases colors2 (f 66) with h1 | h2
  ·
    have h3 : f 64 = 1 := (colors2 _).resolve_left (forbid0 e97 h1 h0)
    have h4 : f 67 = 1 := (colors2 _).resolve_left (forbid1 e101 h1 h0)
    rcases colors2 (f 78) with h5 | h6
    ·
      have h7 : f 72 = 1 := (colors2 _).resolve_left (forbid1 e102 h1 h5)
      have h8 : f 90 = 1 := (colors2 _).resolve_left (forbid2 e104 h1 h5)
      have h9 : f 88 = 1 := (colors2 _).resolve_left (forbid2 e109 h0 h5)
      have h10 : f 77 = 0 := (colors2 _).resolve_right (forbid2 e105 h4 h7)
      have h12 : f 86 = 0 := (colors2 _).resolve_right (forbid0 e119 h9 h8)
      exact e108 ⟨h0.trans h10.symm, h10.trans h12.symm⟩
    ·
      have h16 : f 50 = 0 := (colors2 _).resolve_right (forbid0 e94 h3 h6)
      have h17 : f 89 = 0 := (colors2 _).resolve_right (forbid2 e107 h4 h6)
      have h18 : f 34 = 1 := (colors2 _).resolve_left (forbid0 e72 h16 h1)
      have h19 : f 86 = 1 := (colors2 _).resolve_left (forbid2 e95 h16 h0)
      have h20 : f 43 = 1 := (colors2 _).resolve_left (forbid0 e84 h1 h17)
      have h21 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e7 h18 h4)
      have h22 : f 48 = 0 := (colors2 _).resolve_right (forbid0 e92 h4 h19)
      have h24 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e43 h20 h6)
      have h27 : f 15 = 1 := (colors2 _).resolve_left (forbid2 e3 h21 h24)
      have h31 : f 45 = 1 := (colors2 _).resolve_left (forbid1 e11 h21 h17)
      have h34 : f 30 = 1 := (colors2 _).resolve_left (forbid0 e71 h22 h1)
      exact e56 ⟨h27.trans h34.symm, h34.trans h31.symm⟩
  ·
    rcases colors2 (f 78) with h37 | h38
    ·
      have h39 : f 88 = 1 := (colors2 _).resolve_left (forbid2 e109 h0 h37)
      have h40 : f 77 = 0 := (colors2 _).resolve_right (forbid1 e103 h2 h39)
      have h41 : f 86 = 1 := (colors2 _).resolve_left (forbid2 e108 h0 h40)
      have h43 : f 46 = 0 := (colors2 _).resolve_right (forbid0 e88 h2 h41)
      have h45 : f 90 = 0 := (colors2 _).resolve_right (forbid2 e119 h41 h39)
      exact e90 ⟨h43.trans h0.symm, h0.trans h45.symm⟩
    ·
      have h48 : f 72 = 0 := (colors2 _).resolve_right (forbid1 e102 h2 h38)
      have h49 : f 90 = 0 := (colors2 _).resolve_right (forbid2 e104 h2 h38)
      have h50 : f 64 = 1 := (colors2 _).resolve_left (forbid0 e98 h0 h48)
      have h51 : f 46 = 1 := (colors2 _).resolve_left (forbid0 e90 h0 h49)
      have h53 : f 50 = 0 := (colors2 _).resolve_right (forbid0 e94 h50 h38)
      have h54 : f 86 = 0 := (colors2 _).resolve_right (forbid2 e88 h51 h2)
      exact e95 ⟨h53.trans h0.symm, h0.trans h54.symm⟩

theorem chromatic90 : Exact support90 3 :=
  exact_succ (k := 2) upper90 lower90
theorem first_class_size90 : (support90.filter (fun x => coloring90 x = 0)).card = 21 := by decide

#print axioms chromatic90
#print axioms first_class_size90

def support91 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 12, 13, 14, 16, 17, 21, 22, 23, 28, 37, 38, 41, 43, 44, 45, 48, 50, 51, 52, 55, 57, 69, 70, 71, 75, 76, 78, 79, 80, 84, 86, 87, 89, 90, 91] : List ℕ).toFinset

def coloring91 (x : ℕ) : Fin 3 :=
  if (0x810d8600090102000a3414a : ℕ).testBit x then 0 else
  if (0xc10080000c284010001004 : ℕ).testBit x then 1 else 2

theorem upper91 : Colorable support91 3 :=
  Or.inr ⟨coloring91, by decide⟩

theorem lower91 : ¬ Colorable support91 2 := by
  apply noTwo_of_fixed 45 (by decide)
  intro f hf h0
  have e0 : ¬ (f 1 = f 2 ∧ f 2 = f 3) :=
    hf 1 (by decide) 2 (by decide) (by decide) (by decide)
  have e1 : ¬ (f 1 = f 3 ∧ f 3 = f 5) :=
    hf 1 (by decide) 3 (by decide) (by decide) (by decide)
  have e3 : ¬ (f 1 = f 21 ∧ f 21 = f 41) :=
    hf 1 (by decide) 21 (by decide) (by decide) (by decide)
  have e4 : ¬ (f 1 = f 22 ∧ f 22 = f 43) :=
    hf 1 (by decide) 22 (by decide) (by decide) (by decide)
  have e5 : ¬ (f 1 = f 23 ∧ f 23 = f 45) :=
    hf 1 (by decide) 23 (by decide) (by decide) (by decide)
  have e8 : ¬ (f 1 = f 44 ∧ f 44 = f 87) :=
    hf 1 (by decide) 44 (by decide) (by decide) (by decide)
  have e10 : ¬ (f 2 = f 5 ∧ f 5 = f 8) :=
    hf 2 (by decide) 5 (by decide) (by decide) (by decide)
  have e17 : ¬ (f 3 = f 8 ∧ f 8 = f 13) :=
    hf 3 (by decide) 8 (by decide) (by decide) (by decide)
  have e19 : ¬ (f 3 = f 13 ∧ f 13 = f 23) :=
    hf 3 (by decide) 13 (by decide) (by decide) (by decide)
  have e21 : ¬ (f 3 = f 23 ∧ f 23 = f 43) :=
    hf 3 (by decide) 23 (by decide) (by decide) (by decide)
  have e24 : ¬ (f 3 = f 45 ∧ f 45 = f 87) :=
    hf 3 (by decide) 45 (by decide) (by decide) (by decide)
  have e25 : ¬ (f 5 = f 13 ∧ f 13 = f 21) :=
    hf 5 (by decide) 13 (by decide) (by decide) (by decide)
  have e27 : ¬ (f 5 = f 21 ∧ f 21 = f 37) :=
    hf 5 (by decide) 21 (by decide) (by decide) (by decide)
  have e28 : ¬ (f 5 = f 23 ∧ f 23 = f 41) :=
    hf 5 (by decide) 23 (by decide) (by decide) (by decide)
  have e31 : ¬ (f 5 = f 38 ∧ f 38 = f 71) :=
    hf 5 (by decide) 38 (by decide) (by decide) (by decide)
  have e32 : ¬ (f 5 = f 48 ∧ f 48 = f 91) :=
    hf 5 (by decide) 48 (by decide) (by decide) (by decide)
  have e60 : ¬ (f 13 = f 50 ∧ f 50 = f 87) :=
    hf 13 (by decide) 50 (by decide) (by decide) (by decide)
  have e77 : ¬ (f 21 = f 22 ∧ f 22 = f 23) :=
    hf 21 (by decide) 22 (by decide) (by decide) (by decide)
  have e78 : ¬ (f 21 = f 38 ∧ f 38 = f 55) :=
    hf 21 (by decide) 38 (by decide) (by decide) (by decide)
  have e86 : ¬ (f 23 = f 37 ∧ f 37 = f 51) :=
    hf 23 (by decide) 37 (by decide) (by decide) (by decide)
  have e93 : ¬ (f 37 = f 41 ∧ f 41 = f 45) :=
    hf 37 (by decide) 41 (by decide) (by decide) (by decide)
  have e95 : ¬ (f 38 = f 41 ∧ f 41 = f 44) :=
    hf 38 (by decide) 41 (by decide) (by decide) (by decide)
  have e96 : ¬ (f 38 = f 43 ∧ f 43 = f 48) :=
    hf 38 (by decide) 43 (by decide) (by decide) (by decide)
  have e97 : ¬ (f 38 = f 44 ∧ f 44 = f 50) :=
    hf 38 (by decide) 44 (by decide) (by decide) (by decide)
  have e98 : ¬ (f 38 = f 45 ∧ f 45 = f 52) :=
    hf 38 (by decide) 45 (by decide) (by decide) (by decide)
  have e100 : ¬ (f 41 = f 43 ∧ f 43 = f 45) :=
    hf 41 (by decide) 43 (by decide) (by decide) (by decide)
  have e103 : ¬ (f 43 = f 44 ∧ f 44 = f 45) :=
    hf 43 (by decide) 44 (by decide) (by decide) (by decide)
  have e105 : ¬ (f 43 = f 57 ∧ f 57 = f 71) :=
    hf 43 (by decide) 57 (by decide) (by decide) (by decide)
  have e106 : ¬ (f 44 = f 48 ∧ f 48 = f 52) :=
    hf 44 (by decide) 48 (by decide) (by decide) (by decide)
  have e108 : ¬ (f 45 = f 48 ∧ f 48 = f 51) :=
    hf 45 (by decide) 48 (by decide) (by decide) (by decide)
  have e109 : ¬ (f 45 = f 50 ∧ f 50 = f 55) :=
    hf 45 (by decide) 50 (by decide) (by decide) (by decide)
  have e110 : ¬ (f 45 = f 51 ∧ f 51 = f 57) :=
    hf 45 (by decide) 51 (by decide) (by decide) (by decide)
  have e118 : ¬ (f 51 = f 71 ∧ f 71 = f 91) :=
    hf 51 (by decide) 71 (by decide) (by decide) (by decide)
  rcases colors2 (f 51) with h1 | h2
  ·
    have h3 : f 48 = 1 := (colors2 _).resolve_left (forbid1 e108 h0 h1)
    have h4 : f 57 = 1 := (colors2 _).resolve_left (forbid2 e110 h0 h1)
    rcases colors2 (f 43) with h5 | h6
    ·
      have h7 : f 41 = 1 := (colors2 _).resolve_left (forbid0 e100 h5 h0)
      have h8 : f 44 = 1 := (colors2 _).resolve_left (forbid1 e103 h5 h0)
      have h9 : f 38 = 0 := (colors2 _).resolve_right (forbid0 e95 h7 h8)
      have h11 : f 52 = 0 := (colors2 _).resolve_right (forbid2 e106 h8 h3)
      exact e98 ⟨h9.trans h0.symm, h0.trans h11.symm⟩
    ·
      have h15 : f 38 = 0 := (colors2 _).resolve_right (forbid0 e96 h6 h3)
      have h17 : f 71 = 0 := (colors2 _).resolve_right (forbid2 e105 h6 h4)
      have h18 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e31 h15 h17)
      have h22 : f 91 = 1 := (colors2 _).resolve_left (forbid2 e118 h1 h17)
      exact e32 ⟨h18.trans h3.symm, h3.trans h22.symm⟩
  ·
    rcases colors2 (f 23) with h23 | h24
    ·
      have h25 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e5 h23 h0)
      rcases colors2 (f 3) with h26 | h27
      ·
        have h28 : f 13 = 1 := (colors2 _).resolve_left (forbid1 e19 h26 h23)
        have h29 : f 43 = 1 := (colors2 _).resolve_left (forbid2 e21 h26 h23)
        have h30 : f 87 = 1 := (colors2 _).resolve_left (forbid2 e24 h26 h0)
        have h32 : f 50 = 0 := (colors2 _).resolve_right (forbid1 e60 h28 h30)
        have h34 : f 22 = 0 := (colors2 _).resolve_right (forbid1 e4 h25 h29)
        have h35 : f 44 = 0 := (colors2 _).resolve_right (forbid1 e8 h25 h30)
        have h41 : f 38 = 1 := (colors2 _).resolve_left (forbid0 e97 h35 h32)
        have h42 : f 55 = 1 := (colors2 _).resolve_left (forbid2 e109 h0 h32)
        have h45 : f 21 = 1 := (colors2 _).resolve_left (forbid0 e77 h34 h23)
        exact e78 ⟨h45.trans h41.symm, h41.trans h42.symm⟩
      ·
        have h56 : f 2 = 0 := (colors2 _).resolve_right (forbid1 e0 h25 h27)
        have h57 : f 5 = 0 := (colors2 _).resolve_right (forbid2 e1 h25 h27)
        have h58 : f 8 = 1 := (colors2 _).resolve_left (forbid2 e10 h56 h57)
        have h61 : f 41 = 1 := (colors2 _).resolve_left (forbid2 e28 h57 h23)
        have h62 : f 13 = 0 := (colors2 _).resolve_right (forbid2 e17 h27 h58)
        have h67 : f 21 = 0 := (colors2 _).resolve_right (forbid1 e3 h25 h61)
        exact e25 ⟨h57.trans h62.symm, h62.trans h67.symm⟩
    ·
      have h70 : f 37 = 0 := (colors2 _).resolve_right (forbid1 e86 h24 h2)
      have h72 : f 41 = 1 := (colors2 _).resolve_left (forbid1 e93 h70 h0)
      have h73 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e28 h24 h72)
      have h74 : f 21 = 1 := (colors2 _).resolve_left (forbid1 e27 h73 h70)
      have h76 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e3 h74 h72)
      have h77 : f 22 = 0 := (colors2 _).resolve_right (forbid1 e77 h74 h24)
      have h81 : f 3 = 1 := (colors2 _).resolve_left (forbid1 e1 h76 h73)
      have h82 : f 43 = 1 := (colors2 _).resolve_left (forbid2 e4 h76 h77)
      exact e21 ⟨h81.trans h24.symm, h24.trans h82.symm⟩

theorem chromatic91 : Exact support91 3 :=
  exact_succ (k := 2) upper91 lower91
theorem first_class_size91 : (support91.filter (fun x => coloring91 x = 0)).card = 21 := by decide

#print axioms chromatic91
#print axioms first_class_size91

def support92 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 16, 18, 19, 25, 29, 36, 37, 38, 40, 41, 44, 45, 46, 50, 52, 61, 62, 66, 68, 69, 72, 73, 76, 78, 79, 81, 85, 86, 87, 89, 90, 92] : List ℕ).toFinset

def coloring92 (x : ℕ) : Fin 3 :=
  if (0x1680c30060000250220d0162 : ℕ).testBit x then 0 else
  if (0x6000040014302000000600 : ℕ).testBit x then 1 else 2

theorem upper92 : Colorable support92 3 :=
  Or.inr ⟨coloring92, by decide⟩

theorem lower92 : ¬ Colorable support92 2 := by
  apply noTwo_of_fixed 44 (by decide)
  intro f hf h0
  have e5 : ¬ (f 1 = f 15 ∧ f 15 = f 29) :=
    hf 1 (by decide) 15 (by decide) (by decide) (by decide)
  have e11 : ¬ (f 1 = f 45 ∧ f 45 = f 89) :=
    hf 1 (by decide) 45 (by decide) (by decide) (by decide)
  have e46 : ¬ (f 8 = f 38 ∧ f 38 = f 68) :=
    hf 8 (by decide) 38 (by decide) (by decide) (by decide)
  have e48 : ¬ (f 8 = f 50 ∧ f 50 = f 92) :=
    hf 8 (by decide) 50 (by decide) (by decide) (by decide)
  have e51 : ¬ (f 9 = f 41 ∧ f 41 = f 73) :=
    hf 9 (by decide) 41 (by decide) (by decide) (by decide)
  have e53 : ¬ (f 9 = f 45 ∧ f 45 = f 81) :=
    hf 9 (by decide) 45 (by decide) (by decide) (by decide)
  have e60 : ¬ (f 15 = f 38 ∧ f 38 = f 61) :=
    hf 15 (by decide) 38 (by decide) (by decide) (by decide)
  have e63 : ¬ (f 15 = f 52 ∧ f 52 = f 89) :=
    hf 15 (by decide) 52 (by decide) (by decide) (by decide)
  have e71 : ¬ (f 19 = f 40 ∧ f 40 = f 61) :=
    hf 19 (by decide) 40 (by decide) (by decide) (by decide)
  have e73 : ¬ (f 19 = f 46 ∧ f 46 = f 73) :=
    hf 19 (by decide) 46 (by decide) (by decide) (by decide)
  have e78 : ¬ (f 29 = f 45 ∧ f 45 = f 61) :=
    hf 29 (by decide) 45 (by decide) (by decide) (by decide)
  have e79 : ¬ (f 36 = f 37 ∧ f 37 = f 38) :=
    hf 36 (by decide) 37 (by decide) (by decide) (by decide)
  have e80 : ¬ (f 36 = f 38 ∧ f 38 = f 40) :=
    hf 36 (by decide) 38 (by decide) (by decide) (by decide)
  have e81 : ¬ (f 36 = f 40 ∧ f 40 = f 44) :=
    hf 36 (by decide) 40 (by decide) (by decide) (by decide)
  have e82 : ¬ (f 36 = f 41 ∧ f 41 = f 46) :=
    hf 36 (by decide) 41 (by decide) (by decide) (by decide)
  have e83 : ¬ (f 36 = f 44 ∧ f 44 = f 52) :=
    hf 36 (by decide) 44 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 36 = f 52 ∧ f 52 = f 68) :=
    hf 36 (by decide) 52 (by decide) (by decide) (by decide)
  have e86 : ¬ (f 37 = f 41 ∧ f 41 = f 45) :=
    hf 37 (by decide) 41 (by decide) (by decide) (by decide)
  have e89 : ¬ (f 38 = f 41 ∧ f 41 = f 44) :=
    hf 38 (by decide) 41 (by decide) (by decide) (by decide)
  have e90 : ¬ (f 38 = f 44 ∧ f 44 = f 50) :=
    hf 38 (by decide) 44 (by decide) (by decide) (by decide)
  have e91 : ¬ (f 38 = f 45 ∧ f 45 = f 52) :=
    hf 38 (by decide) 45 (by decide) (by decide) (by decide)
  have e95 : ¬ (f 40 = f 45 ∧ f 45 = f 50) :=
    hf 40 (by decide) 45 (by decide) (by decide) (by decide)
  have e96 : ¬ (f 40 = f 46 ∧ f 46 = f 52) :=
    hf 40 (by decide) 46 (by decide) (by decide) (by decide)
  have e98 : ¬ (f 41 = f 61 ∧ f 61 = f 81) :=
    hf 41 (by decide) 61 (by decide) (by decide) (by decide)
  have e99 : ¬ (f 44 = f 45 ∧ f 45 = f 46) :=
    hf 44 (by decide) 45 (by decide) (by decide) (by decide)
  have e101 : ¬ (f 44 = f 68 ∧ f 68 = f 92) :=
    hf 44 (by decide) 68 (by decide) (by decide) (by decide)
  rcases colors2 (f 38) with h1 | h2
  ·
    have h3 : f 41 = 1 := (colors2 _).resolve_left (forbid1 e89 h1 h0)
    have h4 : f 50 = 1 := (colors2 _).resolve_left (forbid2 e90 h1 h0)
    rcases colors2 (f 36) with h5 | h6
    ·
      have h7 : f 37 = 1 := (colors2 _).resolve_left (forbid1 e79 h5 h1)
      have h8 : f 40 = 1 := (colors2 _).resolve_left (forbid2 e80 h5 h1)
      have h9 : f 52 = 1 := (colors2 _).resolve_left (forbid2 e83 h5 h0)
      have h10 : f 45 = 0 := (colors2 _).resolve_right (forbid2 e86 h7 h3)
      have h11 : f 46 = 0 := (colors2 _).resolve_right (forbid1 e96 h8 h9)
      exact e99 ⟨h0.trans h10.symm, h10.trans h11.symm⟩
    ·
      have h12 : f 46 = 0 := (colors2 _).resolve_right (forbid2 e82 h6 h3)
      have h13 : f 45 = 1 := (colors2 _).resolve_left (forbid1 e99 h0 h12)
      have h15 : f 40 = 0 := (colors2 _).resolve_right (forbid0 e95 h13 h4)
      have h16 : f 52 = 1 := (colors2 _).resolve_left (forbid2 e96 h15 h12)
      have h17 : f 68 = 0 := (colors2 _).resolve_right (forbid2 e84 h6 h16)
      have h19 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e46 h1 h17)
      have h20 : f 92 = 1 := (colors2 _).resolve_left (forbid2 e101 h0 h17)
      exact e48 ⟨h19.trans h4.symm, h4.trans h20.symm⟩
  ·
    rcases colors2 (f 36) with h26 | h27
    ·
      have h28 : f 40 = 1 := (colors2 _).resolve_left (forbid1 e81 h26 h0)
      have h29 : f 52 = 1 := (colors2 _).resolve_left (forbid2 e83 h26 h0)
      have h30 : f 46 = 0 := (colors2 _).resolve_right (forbid1 e96 h28 h29)
      have h31 : f 45 = 0 := (colors2 _).resolve_right (forbid1 e91 h2 h29)
      exact e99 ⟨h0.trans h31.symm, h31.trans h30.symm⟩
    ·
      have h34 : f 37 = 0 := (colors2 _).resolve_right (forbid1 e79 h27 h2)
      have h35 : f 40 = 0 := (colors2 _).resolve_right (forbid2 e80 h27 h2)
      rcases colors2 (f 45) with h36 | h37
      ·
        have h39 : f 41 = 1 := (colors2 _).resolve_left (forbid1 e86 h34 h36)
        have h41 : f 46 = 1 := (colors2 _).resolve_left (forbid2 e99 h0 h36)
        exact e82 ⟨h27.trans h39.symm, h39.trans h41.symm⟩
      ·
        have h43 : f 52 = 0 := (colors2 _).resolve_right (forbid2 e91 h2 h37)
        have h44 : f 46 = 1 := (colors2 _).resolve_left (forbid1 e96 h35 h43)
        have h45 : f 41 = 0 := (colors2 _).resolve_right (forbid1 e82 h27 h44)
        rcases colors2 (f 61) with h46 | h47
        ·
          have h48 : f 19 = 1 := (colors2 _).resolve_left (forbid0 e71 h35 h46)
          have h50 : f 81 = 1 := (colors2 _).resolve_left (forbid2 e98 h45 h46)
          have h53 : f 73 = 0 := (colors2 _).resolve_right (forbid2 e73 h48 h44)
          have h58 : f 9 = 0 := (colors2 _).resolve_right (forbid0 e53 h37 h50)
          exact e51 ⟨h58.trans h45.symm, h45.trans h53.symm⟩
        ·
          have h65 : f 15 = 0 := (colors2 _).resolve_right (forbid0 e60 h2 h47)
          have h66 : f 29 = 0 := (colors2 _).resolve_right (forbid0 e78 h37 h47)
          have h69 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e5 h65 h66)
          have h71 : f 89 = 1 := (colors2 _).resolve_left (forbid2 e63 h65 h43)
          exact e11 ⟨h69.trans h37.symm, h37.trans h71.symm⟩

theorem chromatic92 : Exact support92 3 :=
  exact_succ (k := 2) upper92 lower92
theorem first_class_size92 : (support92.filter (fun x => coloring92 x = 0)).card = 22 := by decide

#print axioms chromatic92
#print axioms first_class_size92

def support93 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 12, 13, 14, 16, 17, 22, 23, 24, 26, 31, 37, 41, 42, 44, 48, 49, 52, 54, 55, 57, 63, 64, 66, 68, 69, 71, 76, 80, 82, 85, 86, 87, 89, 90, 92, 93] : List ℕ).toFinset

def coloring93 (x : ℕ) : Fin 3 :=
  if (0x3605102502c0002080806046 : ℕ).testBit x then 0 else
  if (0x6000900011060005001128 : ℕ).testBit x then 1 else 2

theorem upper93 : Colorable support93 3 :=
  Or.inr ⟨coloring93, by decide⟩

theorem lower93 : ¬ Colorable support93 2 := by
  apply noTwo_of_fixed 44 (by decide)
  intro f hf h0
  have e5 : ¬ (f 2 = f 5 ∧ f 5 = f 8) :=
    hf 2 (by decide) 5 (by decide) (by decide) (by decide)
  have e6 : ¬ (f 2 = f 8 ∧ f 8 = f 14) :=
    hf 2 (by decide) 8 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 2 = f 12 ∧ f 12 = f 22) :=
    hf 2 (by decide) 12 (by decide) (by decide) (by decide)
  have e8 : ¬ (f 2 = f 13 ∧ f 13 = f 24) :=
    hf 2 (by decide) 13 (by decide) (by decide) (by decide)
  have e9 : ¬ (f 2 = f 14 ∧ f 14 = f 26) :=
    hf 2 (by decide) 14 (by decide) (by decide) (by decide)
  have e10 : ¬ (f 2 = f 22 ∧ f 22 = f 42) :=
    hf 2 (by decide) 22 (by decide) (by decide) (by decide)
  have e11 : ¬ (f 2 = f 23 ∧ f 23 = f 44) :=
    hf 2 (by decide) 23 (by decide) (by decide) (by decide)
  have e12 : ¬ (f 2 = f 41 ∧ f 41 = f 80) :=
    hf 2 (by decide) 41 (by decide) (by decide) (by decide)
  have e14 : ¬ (f 2 = f 44 ∧ f 44 = f 86) :=
    hf 2 (by decide) 44 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 3 = f 8 ∧ f 8 = f 13) :=
    hf 3 (by decide) 8 (by decide) (by decide) (by decide)
  have e19 : ¬ (f 3 = f 26 ∧ f 26 = f 49) :=
    hf 3 (by decide) 26 (by decide) (by decide) (by decide)
  have e21 : ¬ (f 3 = f 44 ∧ f 44 = f 85) :=
    hf 3 (by decide) 44 (by decide) (by decide) (by decide)
  have e23 : ¬ (f 5 = f 14 ∧ f 14 = f 23) :=
    hf 5 (by decide) 14 (by decide) (by decide) (by decide)
  have e26 : ¬ (f 5 = f 37 ∧ f 37 = f 69) :=
    hf 5 (by decide) 37 (by decide) (by decide) (by decide)
  have e28 : ¬ (f 6 = f 14 ∧ f 14 = f 22) :=
    hf 6 (by decide) 14 (by decide) (by decide) (by decide)
  have e29 : ¬ (f 6 = f 16 ∧ f 16 = f 26) :=
    hf 6 (by decide) 16 (by decide) (by decide) (by decide)
  have e30 : ¬ (f 6 = f 24 ∧ f 24 = f 42) :=
    hf 6 (by decide) 24 (by decide) (by decide) (by decide)
  have e36 : ¬ (f 8 = f 12 ∧ f 12 = f 16) :=
    hf 8 (by decide) 12 (by decide) (by decide) (by decide)
  have e37 : ¬ (f 8 = f 16 ∧ f 16 = f 24) :=
    hf 8 (by decide) 16 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 8 = f 26 ∧ f 26 = f 44) :=
    hf 8 (by decide) 26 (by decide) (by decide) (by decide)
  have e41 : ¬ (f 8 = f 37 ∧ f 37 = f 66) :=
    hf 8 (by decide) 37 (by decide) (by decide) (by decide)
  have e42 : ¬ (f 8 = f 42 ∧ f 42 = f 76) :=
    hf 8 (by decide) 42 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 8 = f 44 ∧ f 44 = f 80) :=
    hf 8 (by decide) 44 (by decide) (by decide) (by decide)
  have e45 : ¬ (f 12 = f 13 ∧ f 13 = f 14) :=
    hf 12 (by decide) 13 (by decide) (by decide) (by decide)
  have e46 : ¬ (f 12 = f 14 ∧ f 14 = f 16) :=
    hf 12 (by decide) 14 (by decide) (by decide) (by decide)
  have e48 : ¬ (f 12 = f 44 ∧ f 44 = f 76) :=
    hf 12 (by decide) 44 (by decide) (by decide) (by decide)
  have e49 : ¬ (f 12 = f 49 ∧ f 49 = f 86) :=
    hf 12 (by decide) 49 (by decide) (by decide) (by decide)
  have e50 : ¬ (f 12 = f 52 ∧ f 52 = f 92) :=
    hf 12 (by decide) 52 (by decide) (by decide) (by decide)
  have e55 : ¬ (f 13 = f 49 ∧ f 49 = f 85) :=
    hf 13 (by decide) 49 (by decide) (by decide) (by decide)
  have e57 : ¬ (f 14 = f 41 ∧ f 41 = f 68) :=
    hf 14 (by decide) 41 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 16 = f 42 ∧ f 42 = f 68) :=
    hf 16 (by decide) 42 (by decide) (by decide) (by decide)
  have e64 : ¬ (f 16 = f 54 ∧ f 54 = f 92) :=
    hf 16 (by decide) 54 (by decide) (by decide) (by decide)
  have e70 : ¬ (f 22 = f 23 ∧ f 23 = f 24) :=
    hf 22 (by decide) 23 (by decide) (by decide) (by decide)
  have e71 : ¬ (f 22 = f 24 ∧ f 24 = f 26) :=
    hf 22 (by decide) 24 (by decide) (by decide) (by decide)
  have e72 : ¬ (f 22 = f 37 ∧ f 37 = f 52) :=
    hf 22 (by decide) 37 (by decide) (by decide) (by decide)
  have e73 : ¬ (f 22 = f 44 ∧ f 44 = f 66) :=
    hf 22 (by decide) 44 (by decide) (by decide) (by decide)
  have e74 : ¬ (f 22 = f 49 ∧ f 49 = f 76) :=
    hf 22 (by decide) 49 (by decide) (by decide) (by decide)
  have e75 : ¬ (f 22 = f 52 ∧ f 52 = f 82) :=
    hf 22 (by decide) 52 (by decide) (by decide) (by decide)
  have e76 : ¬ (f 22 = f 54 ∧ f 54 = f 86) :=
    hf 22 (by decide) 54 (by decide) (by decide) (by decide)
  have e81 : ¬ (f 24 = f 52 ∧ f 52 = f 80) :=
    hf 24 (by decide) 52 (by decide) (by decide) (by decide)
  have e85 : ¬ (f 26 = f 54 ∧ f 54 = f 82) :=
    hf 26 (by decide) 54 (by decide) (by decide) (by decide)
  have e101 : ¬ (f 44 = f 49 ∧ f 49 = f 54) :=
    hf 44 (by decide) 49 (by decide) (by decide) (by decide)
  have e114 : ¬ (f 52 = f 66 ∧ f 66 = f 80) :=
    hf 52 (by decide) 66 (by decide) (by decide) (by decide)
  have e115 : ¬ (f 52 = f 69 ∧ f 69 = f 86) :=
    hf 52 (by decide) 69 (by decide) (by decide) (by decide)
  have e128 : ¬ (f 68 = f 80 ∧ f 80 = f 92) :=
    hf 68 (by decide) 80 (by decide) (by decide) (by decide)
  have e132 : ¬ (f 80 = f 86 ∧ f 86 = f 92) :=
    hf 80 (by decide) 86 (by decide) (by decide) (by decide)
  rcases colors2 (f 8) with h1 | h2
  ·
    have h3 : f 26 = 1 := (colors2 _).resolve_left (forbid1 e39 h1 h0)
    have h4 : f 80 = 1 := (colors2 _).resolve_left (forbid2 e43 h1 h0)
    rcases colors2 (f 2) with h5 | h6
    ·
      have h7 : f 5 = 1 := (colors2 _).resolve_left (forbid1 e5 h5 h1)
      have h8 : f 14 = 1 := (colors2 _).resolve_left (forbid2 e6 h5 h1)
      have h9 : f 23 = 1 := (colors2 _).resolve_left (forbid1 e11 h5 h0)
      exact e23 ⟨h7.trans h8.symm, h8.trans h9.symm⟩
    ·
      have h11 : f 14 = 0 := (colors2 _).resolve_right (forbid1 e9 h6 h3)
      have h12 : f 41 = 0 := (colors2 _).resolve_right (forbid1 e12 h6 h4)
      have h13 : f 68 = 1 := (colors2 _).resolve_left (forbid2 e57 h11 h12)
      have h14 : f 92 = 0 := (colors2 _).resolve_right (forbid2 e128 h13 h4)
      rcases colors2 (f 16) with h15 | h16
      ·
        have h17 : f 12 = 1 := (colors2 _).resolve_left (forbid1 e36 h1 h15)
        have h18 : f 24 = 1 := (colors2 _).resolve_left (forbid2 e37 h1 h15)
        have h20 : f 54 = 1 := (colors2 _).resolve_left (forbid1 e64 h15 h14)
        have h21 : f 22 = 0 := (colors2 _).resolve_right (forbid2 e7 h6 h17)
        have h23 : f 52 = 0 := (colors2 _).resolve_right (forbid1 e81 h18 h4)
        have h26 : f 82 = 0 := (colors2 _).resolve_right (forbid2 e85 h3 h20)
        exact e75 ⟨h21.trans h23.symm, h23.trans h26.symm⟩
      ·
        have h31 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e29 h16 h3)
        have h32 : f 42 = 0 := (colors2 _).resolve_right (forbid1 e61 h16 h13)
        have h34 : f 22 = 1 := (colors2 _).resolve_left (forbid2 e28 h31 h11)
        have h35 : f 24 = 1 := (colors2 _).resolve_left (forbid1 e30 h31 h32)
        exact e71 ⟨h34.trans h35.symm, h35.trans h3.symm⟩
  ·
    rcases colors2 (f 2) with h47 | h48
    ·
      have h49 : f 23 = 1 := (colors2 _).resolve_left (forbid1 e11 h47 h0)
      have h50 : f 86 = 1 := (colors2 _).resolve_left (forbid2 e14 h47 h0)
      rcases colors2 (f 22) with h51 | h52
      ·
        have h53 : f 12 = 1 := (colors2 _).resolve_left (forbid1 e7 h47 h51)
        have h54 : f 42 = 1 := (colors2 _).resolve_left (forbid2 e10 h47 h51)
        have h58 : f 49 = 0 := (colors2 _).resolve_right (forbid1 e49 h53 h50)
        have h59 : f 76 = 0 := (colors2 _).resolve_right (forbid2 e42 h2 h54)
        exact e74 ⟨h51.trans h58.symm, h58.trans h59.symm⟩
      ·
        have h69 : f 24 = 0 := (colors2 _).resolve_right (forbid2 e70 h52 h49)
        have h70 : f 54 = 0 := (colors2 _).resolve_right (forbid1 e76 h52 h50)
        have h71 : f 13 = 1 := (colors2 _).resolve_left (forbid1 e8 h47 h69)
        have h73 : f 49 = 1 := (colors2 _).resolve_left (forbid1 e101 h0 h70)
        have h74 : f 3 = 0 := (colors2 _).resolve_right (forbid0 e15 h2 h71)
        have h76 : f 85 = 0 := (colors2 _).resolve_right (forbid2 e55 h71 h73)
        exact e21 ⟨h74.trans h0.symm, h0.trans h76.symm⟩
    ·
      have h83 : f 5 = 0 := (colors2 _).resolve_right (forbid1 e5 h48 h2)
      have h84 : f 14 = 0 := (colors2 _).resolve_right (forbid2 e6 h48 h2)
      have h85 : f 23 = 1 := (colors2 _).resolve_left (forbid2 e23 h83 h84)
      rcases colors2 (f 22) with h86 | h87
      ·
        have h89 : f 66 = 1 := (colors2 _).resolve_left (forbid2 e73 h86 h0)
        have h90 : f 37 = 0 := (colors2 _).resolve_right (forbid1 e41 h2 h89)
        have h91 : f 69 = 1 := (colors2 _).resolve_left (forbid2 e26 h83 h90)
        have h92 : f 52 = 1 := (colors2 _).resolve_left (forbid2 e72 h86 h90)
        have h93 : f 86 = 0 := (colors2 _).resolve_right (forbid2 e115 h92 h91)
        have h95 : f 80 = 0 := (colors2 _).resolve_right (forbid2 e114 h92 h89)
        have h96 : f 54 = 1 := (colors2 _).resolve_left (forbid1 e76 h86 h93)
        have h97 : f 92 = 1 := (colors2 _).resolve_left (forbid2 e132 h95 h93)
        have h101 : f 16 = 0 := (colors2 _).resolve_right (forbid0 e64 h96 h97)
        have h107 : f 12 = 0 := (colors2 _).resolve_right (forbid0 e50 h92 h97)
        exact e46 ⟨h107.trans h84.symm, h84.trans h101.symm⟩
      ·
        have h113 : f 12 = 0 := (colors2 _).resolve_right (forbid1 e7 h48 h87)
        have h114 : f 42 = 0 := (colors2 _).resolve_right (forbid2 e10 h48 h87)
        have h115 : f 24 = 0 := (colors2 _).resolve_right (forbid2 e70 h87 h85)
        have h116 : f 13 = 1 := (colors2 _).resolve_left (forbid1 e45 h113 h84)
        have h117 : f 16 = 1 := (colors2 _).resolve_left (forbid2 e46 h113 h84)
        have h118 : f 76 = 1 := (colors2 _).resolve_left (forbid2 e48 h113 h0)
        have h119 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e30 h115 h114)
        have h121 : f 3 = 0 := (colors2 _).resolve_right (forbid0 e15 h2 h116)
        have h123 : f 26 = 0 := (colors2 _).resolve_right (forbid2 e29 h119 h117)
        have h125 : f 49 = 0 := (colors2 _).resolve_right (forbid1 e74 h87 h118)
        exact e19 ⟨h121.trans h123.symm, h123.trans h125.symm⟩

theorem chromatic93 : Exact support93 3 :=
  exact_succ (k := 2) upper93 lower93
theorem first_class_size93 : (support93.filter (fun x => coloring93 x = 0)).card = 21 := by decide

#print axioms chromatic93
#print axioms first_class_size93

def support94 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 10, 16, 17, 18, 20, 21, 23, 25, 33, 36, 37, 39, 43, 44, 45, 47, 50, 52, 55, 59, 62, 64, 70, 72, 73, 75, 76, 77, 81, 83, 84, 86, 89, 90, 93, 94] : List ℕ).toFinset

def coloring94 (x : ℕ) : Fin 3 :=
  if (0x26002200481418a200360144 : ℕ).testBit x then 0 else
  if (0x400019010000800002810422 : ℕ).testBit x then 1 else 2

theorem upper94 : Colorable support94 3 :=
  Or.inr ⟨coloring94, by decide⟩

theorem lower94 : ¬ Colorable support94 2 := by
  apply noTwo_of_fixed 47 (by decide)
  intro f hf h0
  have e0 : ¬ (f 1 = f 2 ∧ f 2 = f 3) :=
    hf 1 (by decide) 2 (by decide) (by decide) (by decide)
  have e1 : ¬ (f 1 = f 3 ∧ f 3 = f 5) :=
    hf 1 (by decide) 3 (by decide) (by decide) (by decide)
  have e2 : ¬ (f 1 = f 17 ∧ f 17 = f 33) :=
    hf 1 (by decide) 17 (by decide) (by decide) (by decide)
  have e3 : ¬ (f 1 = f 20 ∧ f 20 = f 39) :=
    hf 1 (by decide) 20 (by decide) (by decide) (by decide)
  have e4 : ¬ (f 1 = f 23 ∧ f 23 = f 45) :=
    hf 1 (by decide) 23 (by decide) (by decide) (by decide)
  have e5 : ¬ (f 1 = f 37 ∧ f 37 = f 73) :=
    hf 1 (by decide) 37 (by decide) (by decide) (by decide)
  have e6 : ¬ (f 1 = f 39 ∧ f 39 = f 77) :=
    hf 1 (by decide) 39 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 1 = f 45 ∧ f 45 = f 89) :=
    hf 1 (by decide) 45 (by decide) (by decide) (by decide)
  have e12 : ¬ (f 2 = f 23 ∧ f 23 = f 44) :=
    hf 2 (by decide) 23 (by decide) (by decide) (by decide)
  have e21 : ¬ (f 3 = f 20 ∧ f 20 = f 37) :=
    hf 3 (by decide) 20 (by decide) (by decide) (by decide)
  have e22 : ¬ (f 3 = f 21 ∧ f 21 = f 39) :=
    hf 3 (by decide) 21 (by decide) (by decide) (by decide)
  have e23 : ¬ (f 3 = f 23 ∧ f 23 = f 43) :=
    hf 3 (by decide) 23 (by decide) (by decide) (by decide)
  have e24 : ¬ (f 3 = f 25 ∧ f 25 = f 47) :=
    hf 3 (by decide) 25 (by decide) (by decide) (by decide)
  have e27 : ¬ (f 5 = f 21 ∧ f 21 = f 37) :=
    hf 5 (by decide) 21 (by decide) (by decide) (by decide)
  have e57 : ¬ (f 17 = f 20 ∧ f 20 = f 23) :=
    hf 17 (by decide) 20 (by decide) (by decide) (by decide)
  have e58 : ¬ (f 17 = f 21 ∧ f 21 = f 25) :=
    hf 17 (by decide) 21 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 17 = f 25 ∧ f 25 = f 33) :=
    hf 17 (by decide) 25 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 17 = f 45 ∧ f 45 = f 73) :=
    hf 17 (by decide) 45 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 17 = f 47 ∧ f 47 = f 77) :=
    hf 17 (by decide) 47 (by decide) (by decide) (by decide)
  have e63 : ¬ (f 17 = f 50 ∧ f 50 = f 83) :=
    hf 17 (by decide) 50 (by decide) (by decide) (by decide)
  have e73 : ¬ (f 21 = f 23 ∧ f 23 = f 25) :=
    hf 21 (by decide) 23 (by decide) (by decide) (by decide)
  have e74 : ¬ (f 21 = f 33 ∧ f 33 = f 45) :=
    hf 21 (by decide) 33 (by decide) (by decide) (by decide)
  have e75 : ¬ (f 21 = f 47 ∧ f 47 = f 73) :=
    hf 21 (by decide) 47 (by decide) (by decide) (by decide)
  have e78 : ¬ (f 23 = f 33 ∧ f 33 = f 43) :=
    hf 23 (by decide) 33 (by decide) (by decide) (by decide)
  have e79 : ¬ (f 23 = f 39 ∧ f 39 = f 55) :=
    hf 23 (by decide) 39 (by decide) (by decide) (by decide)
  have e80 : ¬ (f 23 = f 50 ∧ f 50 = f 77) :=
    hf 23 (by decide) 50 (by decide) (by decide) (by decide)
  have e85 : ¬ (f 33 = f 36 ∧ f 36 = f 39) :=
    hf 33 (by decide) 36 (by decide) (by decide) (by decide)
  have e86 : ¬ (f 33 = f 39 ∧ f 39 = f 45) :=
    hf 33 (by decide) 39 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 33 = f 44 ∧ f 44 = f 55) :=
    hf 33 (by decide) 44 (by decide) (by decide) (by decide)
  have e88 : ¬ (f 33 = f 55 ∧ f 55 = f 77) :=
    hf 33 (by decide) 55 (by decide) (by decide) (by decide)
  have e89 : ¬ (f 36 = f 43 ∧ f 43 = f 50) :=
    hf 36 (by decide) 43 (by decide) (by decide) (by decide)
  have e94 : ¬ (f 39 = f 43 ∧ f 43 = f 47) :=
    hf 39 (by decide) 43 (by decide) (by decide) (by decide)
  have e95 : ¬ (f 39 = f 47 ∧ f 47 = f 55) :=
    hf 39 (by decide) 47 (by decide) (by decide) (by decide)
  have e97 : ¬ (f 43 = f 44 ∧ f 44 = f 45) :=
    hf 43 (by decide) 44 (by decide) (by decide) (by decide)
  have e98 : ¬ (f 43 = f 45 ∧ f 45 = f 47) :=
    hf 43 (by decide) 45 (by decide) (by decide) (by decide)
  have e101 : ¬ (f 44 = f 47 ∧ f 47 = f 50) :=
    hf 44 (by decide) 47 (by decide) (by decide) (by decide)
  have e136 : ¬ (f 77 = f 83 ∧ f 83 = f 89) :=
    hf 77 (by decide) 83 (by decide) (by decide) (by decide)
  rcases colors2 (f 39) with h1 | h2
  ·
    have h3 : f 43 = 1 := (colors2 _).resolve_left (forbid1 e94 h1 h0)
    have h4 : f 55 = 1 := (colors2 _).resolve_left (forbid2 e95 h1 h0)
    rcases colors2 (f 33) with h5 | h6
    ·
      have h7 : f 36 = 1 := (colors2 _).resolve_left (forbid1 e85 h5 h1)
      have h8 : f 45 = 1 := (colors2 _).resolve_left (forbid2 e86 h5 h1)
      have h10 : f 50 = 0 := (colors2 _).resolve_right (forbid2 e89 h7 h3)
      have h11 : f 44 = 0 := (colors2 _).resolve_right (forbid1 e97 h3 h8)
      exact e101 ⟨h11.trans h0.symm, h0.trans h10.symm⟩
    ·
      have h19 : f 77 = 0 := (colors2 _).resolve_right (forbid2 e88 h6 h4)
      have h22 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e6 h1 h19)
      have h23 : f 17 = 1 := (colors2 _).resolve_left (forbid0 e62 h0 h19)
      exact e2 ⟨h22.trans h23.symm, h23.trans h6.symm⟩
  ·
    rcases colors2 (f 45) with h32 | h33
    ·
      have h34 : f 43 = 1 := (colors2 _).resolve_left (forbid0 e98 h32 h0)
      rcases colors2 (f 3) with h35 | h36
      ·
        have h37 : f 25 = 1 := (colors2 _).resolve_left (forbid1 e24 h35 h0)
        rcases colors2 (f 1) with h38 | h39
        ·
          have h40 : f 2 = 1 := (colors2 _).resolve_left (forbid1 e0 h38 h35)
          have h42 : f 23 = 1 := (colors2 _).resolve_left (forbid1 e4 h38 h32)
          have h46 : f 44 = 0 := (colors2 _).resolve_right (forbid2 e12 h40 h42)
          have h52 : f 33 = 0 := (colors2 _).resolve_right (forbid1 e78 h42 h34)
          have h53 : f 55 = 0 := (colors2 _).resolve_right (forbid2 e79 h42 h2)
          exact e87 ⟨h52.trans h46.symm, h46.trans h53.symm⟩
        ·
          have h58 : f 20 = 0 := (colors2 _).resolve_right (forbid1 e3 h39 h2)
          have h59 : f 77 = 0 := (colors2 _).resolve_right (forbid2 e6 h39 h2)
          have h60 : f 37 = 1 := (colors2 _).resolve_left (forbid2 e21 h35 h58)
          have h62 : f 17 = 1 := (colors2 _).resolve_left (forbid0 e62 h0 h59)
          have h64 : f 73 = 0 := (colors2 _).resolve_right (forbid2 e5 h39 h60)
          have h68 : f 21 = 0 := (colors2 _).resolve_right (forbid1 e58 h62 h37)
          exact e75 ⟨h68.trans h0.symm, h0.trans h64.symm⟩
      ·
        have h70 : f 21 = 0 := (colors2 _).resolve_right (forbid1 e22 h36 h2)
        have h71 : f 23 = 0 := (colors2 _).resolve_right (forbid1 e23 h36 h34)
        have h74 : f 25 = 1 := (colors2 _).resolve_left (forbid2 e73 h70 h71)
        have h75 : f 33 = 1 := (colors2 _).resolve_left (forbid1 e74 h70 h32)
        have h78 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e4 h71 h32)
        have h80 : f 17 = 0 := (colors2 _).resolve_right (forbid0 e59 h74 h75)
        have h89 : f 20 = 0 := (colors2 _).resolve_right (forbid1 e3 h78 h2)
        exact e57 ⟨h80.trans h89.symm, h89.trans h71.symm⟩
    ·
      have h93 : f 33 = 0 := (colors2 _).resolve_right (forbid0 e86 h2 h33)
      rcases colors2 (f 1) with h94 | h95
      ·
        have h96 : f 17 = 1 := (colors2 _).resolve_left (forbid1 e2 h94 h93)
        have h98 : f 73 = 0 := (colors2 _).resolve_right (forbid2 e61 h96 h33)
        have h100 : f 37 = 1 := (colors2 _).resolve_left (forbid1 e5 h94 h98)
        have h101 : f 21 = 1 := (colors2 _).resolve_left (forbid0 e75 h0 h98)
        have h105 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e27 h101 h100)
        have h107 : f 3 = 0 := (colors2 _).resolve_right (forbid0 e22 h101 h2)
        exact e1 ⟨h94.trans h107.symm, h107.trans h105.symm⟩
      ·
        have h114 : f 20 = 0 := (colors2 _).resolve_right (forbid1 e3 h95 h2)
        have h115 : f 23 = 0 := (colors2 _).resolve_right (forbid1 e4 h95 h33)
        have h116 : f 77 = 0 := (colors2 _).resolve_right (forbid2 e6 h95 h2)
        have h117 : f 89 = 0 := (colors2 _).resolve_right (forbid2 e7 h95 h33)
        have h118 : f 17 = 1 := (colors2 _).resolve_left (forbid0 e57 h114 h115)
        have h120 : f 50 = 1 := (colors2 _).resolve_left (forbid1 e80 h115 h116)
        have h123 : f 83 = 1 := (colors2 _).resolve_left (forbid1 e136 h116 h117)
        exact e63 ⟨h118.trans h120.symm, h120.trans h123.symm⟩

theorem chromatic94 : Exact support94 3 :=
  exact_succ (k := 2) upper94 lower94
theorem first_class_size94 : (support94.filter (fun x => coloring94 x = 0)).card = 21 := by decide

#print axioms chromatic94
#print axioms first_class_size94

def support95 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 16, 17, 19, 20, 22, 26, 37, 38, 39, 41, 42, 44, 46, 49, 51, 52, 53, 63, 64, 69, 70, 71, 73, 78, 79, 81, 82, 84, 88, 89, 90, 92, 93, 95] : List ℕ).toFinset

def coloring95 (x : ℕ) : Fin 3 :=
  if (0xa406c04100200220045a0264 : ℕ).testBit x then 0 else
  if (0x11000a0000a44800001000a : ℕ).testBit x then 1 else 2

theorem upper95 : Colorable support95 3 :=
  Or.inr ⟨coloring95, by decide⟩

theorem lower95 : ¬ Colorable support95 2 := by
  apply noTwo_of_fixed 49 (by decide)
  intro f hf h0
  have e21 : ¬ (f 3 = f 26 ∧ f 26 = f 49) :=
    hf 3 (by decide) 26 (by decide) (by decide) (by decide)
  have e25 : ¬ (f 3 = f 42 ∧ f 42 = f 81) :=
    hf 3 (by decide) 42 (by decide) (by decide) (by decide)
  have e26 : ¬ (f 3 = f 46 ∧ f 46 = f 89) :=
    hf 3 (by decide) 46 (by decide) (by decide) (by decide)
  have e27 : ¬ (f 3 = f 49 ∧ f 49 = f 95) :=
    hf 3 (by decide) 49 (by decide) (by decide) (by decide)
  have e35 : ¬ (f 6 = f 16 ∧ f 16 = f 26) :=
    hf 6 (by decide) 16 (by decide) (by decide) (by decide)
  have e37 : ¬ (f 6 = f 26 ∧ f 26 = f 46) :=
    hf 6 (by decide) 26 (by decide) (by decide) (by decide)
  have e41 : ¬ (f 6 = f 49 ∧ f 49 = f 92) :=
    hf 6 (by decide) 49 (by decide) (by decide) (by decide)
  have e48 : ¬ (f 9 = f 39 ∧ f 39 = f 69) :=
    hf 9 (by decide) 39 (by decide) (by decide) (by decide)
  have e50 : ¬ (f 9 = f 44 ∧ f 44 = f 79) :=
    hf 9 (by decide) 44 (by decide) (by decide) (by decide)
  have e51 : ¬ (f 9 = f 49 ∧ f 49 = f 89) :=
    hf 9 (by decide) 49 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 16 = f 49 ∧ f 49 = f 82) :=
    hf 16 (by decide) 49 (by decide) (by decide) (by decide)
  have e65 : ¬ (f 17 = f 44 ∧ f 44 = f 71) :=
    hf 17 (by decide) 44 (by decide) (by decide) (by decide)
  have e66 : ¬ (f 17 = f 49 ∧ f 49 = f 81) :=
    hf 17 (by decide) 49 (by decide) (by decide) (by decide)
  have e67 : ¬ (f 17 = f 53 ∧ f 53 = f 89) :=
    hf 17 (by decide) 53 (by decide) (by decide) (by decide)
  have e69 : ¬ (f 19 = f 44 ∧ f 44 = f 69) :=
    hf 19 (by decide) 44 (by decide) (by decide) (by decide)
  have e71 : ¬ (f 19 = f 49 ∧ f 49 = f 79) :=
    hf 19 (by decide) 49 (by decide) (by decide) (by decide)
  have e77 : ¬ (f 22 = f 46 ∧ f 46 = f 70) :=
    hf 22 (by decide) 46 (by decide) (by decide) (by decide)
  have e78 : ¬ (f 22 = f 52 ∧ f 52 = f 82) :=
    hf 22 (by decide) 52 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 38 = f 41 ∧ f 41 = f 44) :=
    hf 38 (by decide) 41 (by decide) (by decide) (by decide)
  have e88 : ¬ (f 38 = f 42 ∧ f 42 = f 46) :=
    hf 38 (by decide) 42 (by decide) (by decide) (by decide)
  have e92 : ¬ (f 39 = f 44 ∧ f 44 = f 49) :=
    hf 39 (by decide) 44 (by decide) (by decide) (by decide)
  have e93 : ¬ (f 39 = f 46 ∧ f 46 = f 53) :=
    hf 39 (by decide) 46 (by decide) (by decide) (by decide)
  have e95 : ¬ (f 39 = f 64 ∧ f 64 = f 89) :=
    hf 39 (by decide) 64 (by decide) (by decide) (by decide)
  have e96 : ¬ (f 41 = f 46 ∧ f 46 = f 51) :=
    hf 41 (by decide) 46 (by decide) (by decide) (by decide)
  have e103 : ¬ (f 46 = f 49 ∧ f 49 = f 52) :=
    hf 46 (by decide) 49 (by decide) (by decide) (by decide)
  have e104 : ¬ (f 46 = f 64 ∧ f 64 = f 82) :=
    hf 46 (by decide) 64 (by decide) (by decide) (by decide)
  have e105 : ¬ (f 46 = f 69 ∧ f 69 = f 92) :=
    hf 46 (by decide) 69 (by decide) (by decide) (by decide)
  have e106 : ¬ (f 49 = f 51 ∧ f 51 = f 53) :=
    hf 49 (by decide) 51 (by decide) (by decide) (by decide)
  have e108 : ¬ (f 49 = f 69 ∧ f 69 = f 89) :=
    hf 49 (by decide) 69 (by decide) (by decide) (by decide)
  have e110 : ¬ (f 51 = f 52 ∧ f 52 = f 53) :=
    hf 51 (by decide) 52 (by decide) (by decide) (by decide)
  have e111 : ¬ (f 51 = f 70 ∧ f 70 = f 89) :=
    hf 51 (by decide) 70 (by decide) (by decide) (by decide)
  have e116 : ¬ (f 53 = f 71 ∧ f 71 = f 89) :=
    hf 53 (by decide) 71 (by decide) (by decide) (by decide)
  have e128 : ¬ (f 69 = f 82 ∧ f 82 = f 95) :=
    hf 69 (by decide) 82 (by decide) (by decide) (by decide)
  have e141 : ¬ (f 89 = f 92 ∧ f 92 = f 95) :=
    hf 89 (by decide) 92 (by decide) (by decide) (by decide)
  rcases colors2 (f 3) with h1 | h2
  ·
    have h3 : f 26 = 1 := (colors2 _).resolve_left (forbid1 e21 h1 h0)
    have h4 : f 95 = 1 := (colors2 _).resolve_left (forbid2 e27 h1 h0)
    rcases colors2 (f 89) with h5 | h6
    ·
      have h7 : f 46 = 1 := (colors2 _).resolve_left (forbid1 e26 h1 h5)
      have h9 : f 69 = 1 := (colors2 _).resolve_left (forbid1 e108 h0 h5)
      have h10 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e37 h3 h7)
      have h11 : f 92 = 0 := (colors2 _).resolve_right (forbid2 e105 h7 h9)
      exact e41 ⟨h10.trans h0.symm, h0.trans h11.symm⟩
    ·
      have h16 : f 92 = 0 := (colors2 _).resolve_right (forbid1 e141 h6 h4)
      have h17 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e41 h0 h16)
      have h18 : f 16 = 0 := (colors2 _).resolve_right (forbid1 e35 h17 h3)
      have h19 : f 46 = 0 := (colors2 _).resolve_right (forbid2 e37 h17 h3)
      have h20 : f 82 = 1 := (colors2 _).resolve_left (forbid2 e62 h18 h0)
      have h22 : f 69 = 1 := (colors2 _).resolve_left (forbid1 e105 h19 h16)
      exact e128 ⟨h22.trans h20.symm, h20.trans h4.symm⟩
  ·
    rcases colors2 (f 89) with h25 | h26
    ·
      have h27 : f 9 = 1 := (colors2 _).resolve_left (forbid0 e51 h0 h25)
      have h28 : f 69 = 1 := (colors2 _).resolve_left (forbid1 e108 h0 h25)
      have h30 : f 39 = 0 := (colors2 _).resolve_right (forbid1 e48 h27 h28)
      have h32 : f 44 = 1 := (colors2 _).resolve_left (forbid1 e92 h30 h0)
      have h36 : f 79 = 0 := (colors2 _).resolve_right (forbid2 e50 h27 h32)
      have h37 : f 19 = 0 := (colors2 _).resolve_right (forbid0 e69 h32 h28)
      exact e71 ⟨h37.trans h0.symm, h0.trans h36.symm⟩
    ·
      have h48 : f 46 = 0 := (colors2 _).resolve_right (forbid1 e26 h2 h26)
      have h49 : f 52 = 1 := (colors2 _).resolve_left (forbid2 e103 h48 h0)
      rcases colors2 (f 53) with h50 | h51
      ·
        have h52 : f 39 = 1 := (colors2 _).resolve_left (forbid0 e93 h48 h50)
        have h53 : f 51 = 1 := (colors2 _).resolve_left (forbid1 e106 h0 h50)
        have h56 : f 64 = 0 := (colors2 _).resolve_right (forbid1 e95 h52 h26)
        have h57 : f 70 = 0 := (colors2 _).resolve_right (forbid1 e111 h53 h26)
        have h61 : f 82 = 1 := (colors2 _).resolve_left (forbid2 e104 h48 h56)
        have h63 : f 22 = 1 := (colors2 _).resolve_left (forbid0 e77 h48 h57)
        exact e78 ⟨h63.trans h49.symm, h49.trans h61.symm⟩
      ·
        have h73 : f 17 = 0 := (colors2 _).resolve_right (forbid0 e67 h51 h26)
        have h74 : f 51 = 0 := (colors2 _).resolve_right (forbid0 e110 h49 h51)
        have h75 : f 71 = 0 := (colors2 _).resolve_right (forbid1 e116 h51 h26)
        have h76 : f 44 = 1 := (colors2 _).resolve_left (forbid1 e65 h73 h75)
        have h77 : f 81 = 1 := (colors2 _).resolve_left (forbid2 e66 h73 h0)
        have h78 : f 41 = 1 := (colors2 _).resolve_left (forbid0 e96 h48 h74)
        have h80 : f 38 = 0 := (colors2 _).resolve_right (forbid0 e87 h78 h76)
        have h82 : f 42 = 0 := (colors2 _).resolve_right (forbid1 e25 h2 h77)
        exact e88 ⟨h80.trans h82.symm, h82.trans h48.symm⟩

theorem chromatic95 : Exact support95 3 :=
  exact_succ (k := 2) upper95 lower95
theorem first_class_size95 : (support95.filter (fun x => coloring95 x = 0)).card = 21 := by decide

#print axioms chromatic95
#print axioms first_class_size95

def support96 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 16, 17, 19, 26, 33, 34, 38, 39, 41, 43, 44, 46, 50, 51, 52, 54, 55, 57, 71, 72, 73, 77, 78, 79, 82, 83, 84, 86, 91, 92, 94, 95, 96] : List ℕ).toFinset

def coloring96 (x : ℕ) : Fin 3 :=
  if (0x118144000029442c60002806c : ℕ).testBit x then 0 else
  if (0x4801800048100004000600 : ℕ).testBit x then 1 else 2

theorem upper96 : Colorable support96 3 :=
  Or.inr ⟨coloring96, by decide⟩

theorem lower96 : ¬ Colorable support96 2 := by
  apply noTwo_of_fixed 50 (by decide)
  intro f hf h0
  have e2 : ¬ (f 1 = f 5 ∧ f 5 = f 9) :=
    hf 1 (by decide) 5 (by decide) (by decide) (by decide)
  have e3 : ¬ (f 1 = f 8 ∧ f 8 = f 15) :=
    hf 1 (by decide) 8 (by decide) (by decide) (by decide)
  have e4 : ¬ (f 1 = f 9 ∧ f 9 = f 17) :=
    hf 1 (by decide) 9 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 1 = f 26 ∧ f 26 = f 51) :=
    hf 1 (by decide) 26 (by decide) (by decide) (by decide)
  have e10 : ¬ (f 2 = f 5 ∧ f 5 = f 8) :=
    hf 2 (by decide) 5 (by decide) (by decide) (by decide)
  have e13 : ¬ (f 2 = f 26 ∧ f 26 = f 50) :=
    hf 2 (by decide) 26 (by decide) (by decide) (by decide)
  have e14 : ¬ (f 2 = f 43 ∧ f 43 = f 84) :=
    hf 2 (by decide) 43 (by decide) (by decide) (by decide)
  have e17 : ¬ (f 3 = f 9 ∧ f 9 = f 15) :=
    hf 3 (by decide) 9 (by decide) (by decide) (by decide)
  have e19 : ¬ (f 3 = f 38 ∧ f 38 = f 73) :=
    hf 3 (by decide) 38 (by decide) (by decide) (by decide)
  have e24 : ¬ (f 5 = f 38 ∧ f 38 = f 71) :=
    hf 5 (by decide) 38 (by decide) (by decide) (by decide)
  have e28 : ¬ (f 5 = f 50 ∧ f 50 = f 95) :=
    hf 5 (by decide) 50 (by decide) (by decide) (by decide)
  have e37 : ¬ (f 8 = f 9 ∧ f 9 = f 10) :=
    hf 8 (by decide) 9 (by decide) (by decide) (by decide)
  have e38 : ¬ (f 8 = f 17 ∧ f 17 = f 26) :=
    hf 8 (by decide) 17 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 8 = f 26 ∧ f 26 = f 44) :=
    hf 8 (by decide) 26 (by decide) (by decide) (by decide)
  have e40 : ¬ (f 8 = f 43 ∧ f 43 = f 78) :=
    hf 8 (by decide) 43 (by decide) (by decide) (by decide)
  have e41 : ¬ (f 8 = f 46 ∧ f 46 = f 84) :=
    hf 8 (by decide) 46 (by decide) (by decide) (by decide)
  have e42 : ¬ (f 8 = f 50 ∧ f 50 = f 92) :=
    hf 8 (by decide) 50 (by decide) (by decide) (by decide)
  have e44 : ¬ (f 8 = f 52 ∧ f 52 = f 96) :=
    hf 8 (by decide) 52 (by decide) (by decide) (by decide)
  have e45 : ¬ (f 9 = f 26 ∧ f 26 = f 43) :=
    hf 9 (by decide) 26 (by decide) (by decide) (by decide)
  have e51 : ¬ (f 9 = f 50 ∧ f 50 = f 91) :=
    hf 9 (by decide) 50 (by decide) (by decide) (by decide)
  have e52 : ¬ (f 9 = f 52 ∧ f 52 = f 95) :=
    hf 9 (by decide) 52 (by decide) (by decide) (by decide)
  have e57 : ¬ (f 10 = f 52 ∧ f 52 = f 94) :=
    hf 10 (by decide) 52 (by decide) (by decide) (by decide)
  have e73 : ¬ (f 17 = f 44 ∧ f 44 = f 71) :=
    hf 17 (by decide) 44 (by decide) (by decide) (by decide)
  have e74 : ¬ (f 17 = f 50 ∧ f 50 = f 83) :=
    hf 17 (by decide) 50 (by decide) (by decide) (by decide)
  have e75 : ¬ (f 17 = f 54 ∧ f 54 = f 91) :=
    hf 17 (by decide) 54 (by decide) (by decide) (by decide)
  have e82 : ¬ (f 26 = f 38 ∧ f 38 = f 50) :=
    hf 26 (by decide) 38 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 26 = f 52 ∧ f 52 = f 78) :=
    hf 26 (by decide) 52 (by decide) (by decide) (by decide)
  have e95 : ¬ (f 38 = f 44 ∧ f 44 = f 50) :=
    hf 38 (by decide) 44 (by decide) (by decide) (by decide)
  have e96 : ¬ (f 38 = f 46 ∧ f 46 = f 54) :=
    hf 38 (by decide) 46 (by decide) (by decide) (by decide)
  have e102 : ¬ (f 43 = f 50 ∧ f 50 = f 57) :=
    hf 43 (by decide) 50 (by decide) (by decide) (by decide)
  have e106 : ¬ (f 50 = f 51 ∧ f 51 = f 52) :=
    hf 50 (by decide) 51 (by decide) (by decide) (by decide)
  have e107 : ¬ (f 50 = f 52 ∧ f 52 = f 54) :=
    hf 50 (by decide) 52 (by decide) (by decide) (by decide)
  have e109 : ¬ (f 50 = f 72 ∧ f 72 = f 94) :=
    hf 50 (by decide) 72 (by decide) (by decide) (by decide)
  have e110 : ¬ (f 50 = f 73 ∧ f 73 = f 96) :=
    hf 50 (by decide) 73 (by decide) (by decide) (by decide)
  have e111 : ¬ (f 51 = f 54 ∧ f 54 = f 57) :=
    hf 51 (by decide) 54 (by decide) (by decide) (by decide)
  have e114 : ¬ (f 52 = f 72 ∧ f 72 = f 92) :=
    hf 52 (by decide) 72 (by decide) (by decide) (by decide)
  have e115 : ¬ (f 52 = f 73 ∧ f 73 = f 94) :=
    hf 52 (by decide) 73 (by decide) (by decide) (by decide)
  have e118 : ¬ (f 71 = f 72 ∧ f 72 = f 73) :=
    hf 71 (by decide) 72 (by decide) (by decide) (by decide)
  have e120 : ¬ (f 71 = f 83 ∧ f 83 = f 95) :=
    hf 71 (by decide) 83 (by decide) (by decide) (by decide)
  rcases colors2 (f 26) with h1 | h2
  ·
    have h3 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e13 h1 h0)
    have h4 : f 38 = 1 := (colors2 _).resolve_left (forbid1 e82 h1 h0)
    rcases colors2 (f 52) with h5 | h6
    ·
      have h8 : f 78 = 1 := (colors2 _).resolve_left (forbid2 e84 h1 h5)
      have h9 : f 51 = 1 := (colors2 _).resolve_left (forbid1 e106 h0 h5)
      have h10 : f 54 = 1 := (colors2 _).resolve_left (forbid2 e107 h0 h5)
      have h11 : f 57 = 0 := (colors2 _).resolve_right (forbid2 e111 h9 h10)
      have h12 : f 46 = 0 := (colors2 _).resolve_right (forbid1 e96 h4 h10)
      have h13 : f 43 = 1 := (colors2 _).resolve_left (forbid0 e102 h0 h11)
      have h15 : f 84 = 0 := (colors2 _).resolve_right (forbid2 e14 h3 h13)
      have h16 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e40 h13 h8)
      exact e41 ⟨h16.trans h12.symm, h12.trans h15.symm⟩
    ·
      rcases colors2 (f 8) with h22 | h23
      ·
        have h24 : f 17 = 1 := (colors2 _).resolve_left (forbid1 e38 h22 h1)
        have h25 : f 44 = 1 := (colors2 _).resolve_left (forbid2 e39 h22 h1)
        have h26 : f 92 = 1 := (colors2 _).resolve_left (forbid2 e42 h22 h0)
        have h27 : f 71 = 0 := (colors2 _).resolve_right (forbid2 e73 h24 h25)
        have h30 : f 72 = 0 := (colors2 _).resolve_right (forbid1 e114 h6 h26)
        have h31 : f 73 = 1 := (colors2 _).resolve_left (forbid2 e118 h27 h30)
        have h34 : f 94 = 1 := (colors2 _).resolve_left (forbid2 e109 h0 h30)
        exact e115 ⟨h6.trans h31.symm, h31.trans h34.symm⟩
      ·
        have h37 : f 5 = 0 := (colors2 _).resolve_right (forbid1 e10 h3 h23)
        have h38 : f 96 = 0 := (colors2 _).resolve_right (forbid2 e44 h23 h6)
        have h39 : f 95 = 1 := (colors2 _).resolve_left (forbid2 e28 h37 h0)
        have h40 : f 73 = 1 := (colors2 _).resolve_left (forbid1 e110 h0 h38)
        have h41 : f 9 = 0 := (colors2 _).resolve_right (forbid0 e52 h6 h39)
        have h44 : f 3 = 0 := (colors2 _).resolve_right (forbid0 e19 h4 h40)
        have h46 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e2 h37 h41)
        have h48 : f 15 = 1 := (colors2 _).resolve_left (forbid2 e17 h44 h41)
        exact e3 ⟨h46.trans h23.symm, h23.trans h48.symm⟩
  ·
    rcases colors2 (f 52) with h55 | h56
    ·
      have h57 : f 51 = 1 := (colors2 _).resolve_left (forbid1 e106 h0 h55)
      have h58 : f 54 = 1 := (colors2 _).resolve_left (forbid2 e107 h0 h55)
      have h59 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e7 h2 h57)
      have h60 : f 57 = 0 := (colors2 _).resolve_right (forbid2 e111 h57 h58)
      have h62 : f 43 = 1 := (colors2 _).resolve_left (forbid0 e102 h0 h60)
      have h63 : f 9 = 0 := (colors2 _).resolve_right (forbid0 e45 h2 h62)
      have h65 : f 17 = 1 := (colors2 _).resolve_left (forbid2 e4 h59 h63)
      have h67 : f 91 = 1 := (colors2 _).resolve_left (forbid2 e51 h63 h0)
      exact e75 ⟨h65.trans h58.symm, h58.trans h67.symm⟩
    ·
      have h73 : f 78 = 0 := (colors2 _).resolve_right (forbid2 e84 h2 h56)
      rcases colors2 (f 8) with h74 | h75
      ·
        have h76 : f 43 = 1 := (colors2 _).resolve_left (forbid1 e40 h74 h73)
        have h77 : f 92 = 1 := (colors2 _).resolve_left (forbid2 e42 h74 h0)
        have h78 : f 9 = 0 := (colors2 _).resolve_right (forbid0 e45 h2 h76)
        have h80 : f 72 = 0 := (colors2 _).resolve_right (forbid1 e114 h56 h77)
        have h81 : f 10 = 1 := (colors2 _).resolve_left (forbid2 e37 h74 h78)
        have h85 : f 94 = 1 := (colors2 _).resolve_left (forbid2 e109 h0 h80)
        exact e57 ⟨h81.trans h56.symm, h56.trans h85.symm⟩
      ·
        have h89 : f 17 = 0 := (colors2 _).resolve_right (forbid1 e38 h75 h2)
        have h90 : f 44 = 0 := (colors2 _).resolve_right (forbid2 e39 h75 h2)
        have h92 : f 71 = 1 := (colors2 _).resolve_left (forbid2 e73 h89 h90)
        have h93 : f 83 = 1 := (colors2 _).resolve_left (forbid2 e74 h89 h0)
        have h96 : f 38 = 1 := (colors2 _).resolve_left (forbid0 e95 h90 h0)
        have h98 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e24 h96 h92)
        have h102 : f 95 = 0 := (colors2 _).resolve_right (forbid2 e120 h92 h93)
        exact e28 ⟨h98.trans h0.symm, h0.trans h102.symm⟩

theorem chromatic96 : Exact support96 3 :=
  exact_succ (k := 2) upper96 lower96
theorem first_class_size96 : (support96.filter (fun x => coloring96 x = 0)).card = 22 := by decide

#print axioms chromatic96
#print axioms first_class_size96

def support97 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 14, 15, 16, 18, 19, 26, 32, 34, 35, 39, 40, 41, 44, 46, 47, 48, 54, 57, 58, 67, 69, 71, 72, 76, 78, 79, 81, 82, 83, 88, 89, 91, 92, 95, 96, 97] : List ℕ).toFinset

def coloring97 (x : ℕ) : Fin 3 :=
  if (0x31a0851800600028d0401430a : ℕ).testBit x then 0 else
  if (0x10680280041900000040024 : ℕ).testBit x then 1 else 2

theorem upper97 : Colorable support97 3 :=
  Or.inr ⟨coloring97, by decide⟩

theorem lower97 : ¬ Colorable support97 2 := by
  apply noTwo_of_fixed 47 (by decide)
  intro f hf h0
  have e6 : ¬ (f 1 = f 35 ∧ f 35 = f 69) :=
    hf 1 (by decide) 35 (by decide) (by decide) (by decide)
  have e9 : ¬ (f 1 = f 46 ∧ f 46 = f 91) :=
    hf 1 (by decide) 46 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 2 = f 18 ∧ f 18 = f 34) :=
    hf 2 (by decide) 18 (by decide) (by decide) (by decide)
  have e17 : ¬ (f 2 = f 40 ∧ f 40 = f 78) :=
    hf 2 (by decide) 40 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 2 = f 47 ∧ f 47 = f 92) :=
    hf 2 (by decide) 47 (by decide) (by decide) (by decide)
  have e26 : ¬ (f 5 = f 26 ∧ f 26 = f 47) :=
    hf 5 (by decide) 26 (by decide) (by decide) (by decide)
  have e28 : ¬ (f 5 = f 47 ∧ f 47 = f 89) :=
    hf 5 (by decide) 47 (by decide) (by decide) (by decide)
  have e29 : ¬ (f 5 = f 48 ∧ f 48 = f 91) :=
    hf 5 (by decide) 48 (by decide) (by decide) (by decide)
  have e31 : ¬ (f 6 = f 19 ∧ f 19 = f 32) :=
    hf 6 (by decide) 19 (by decide) (by decide) (by decide)
  have e36 : ¬ (f 6 = f 44 ∧ f 44 = f 82) :=
    hf 6 (by decide) 44 (by decide) (by decide) (by decide)
  have e47 : ¬ (f 14 = f 16 ∧ f 16 = f 18) :=
    hf 14 (by decide) 16 (by decide) (by decide) (by decide)
  have e48 : ¬ (f 14 = f 34 ∧ f 34 = f 54) :=
    hf 14 (by decide) 34 (by decide) (by decide) (by decide)
  have e49 : ¬ (f 14 = f 46 ∧ f 46 = f 78) :=
    hf 14 (by decide) 46 (by decide) (by decide) (by decide)
  have e50 : ¬ (f 14 = f 48 ∧ f 48 = f 82) :=
    hf 14 (by decide) 48 (by decide) (by decide) (by decide)
  have e54 : ¬ (f 16 = f 32 ∧ f 32 = f 48) :=
    hf 16 (by decide) 32 (by decide) (by decide) (by decide)
  have e57 : ¬ (f 16 = f 46 ∧ f 46 = f 76) :=
    hf 16 (by decide) 46 (by decide) (by decide) (by decide)
  have e58 : ¬ (f 16 = f 47 ∧ f 47 = f 78) :=
    hf 16 (by decide) 47 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 16 = f 54 ∧ f 54 = f 92) :=
    hf 16 (by decide) 54 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 18 = f 32 ∧ f 32 = f 46) :=
    hf 18 (by decide) 32 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 18 = f 47 ∧ f 47 = f 76) :=
    hf 18 (by decide) 47 (by decide) (by decide) (by decide)
  have e63 : ¬ (f 18 = f 48 ∧ f 48 = f 78) :=
    hf 18 (by decide) 48 (by decide) (by decide) (by decide)
  have e65 : ¬ (f 19 = f 44 ∧ f 44 = f 69) :=
    hf 19 (by decide) 44 (by decide) (by decide) (by decide)
  have e71 : ¬ (f 26 = f 54 ∧ f 54 = f 82) :=
    hf 26 (by decide) 54 (by decide) (by decide) (by decide)
  have e73 : ¬ (f 32 = f 39 ∧ f 39 = f 46) :=
    hf 32 (by decide) 39 (by decide) (by decide) (by decide)
  have e74 : ¬ (f 32 = f 40 ∧ f 40 = f 48) :=
    hf 32 (by decide) 40 (by decide) (by decide) (by decide)
  have e75 : ¬ (f 32 = f 54 ∧ f 54 = f 76) :=
    hf 32 (by decide) 54 (by decide) (by decide) (by decide)
  have e77 : ¬ (f 34 = f 39 ∧ f 39 = f 44) :=
    hf 34 (by decide) 39 (by decide) (by decide) (by decide)
  have e78 : ¬ (f 34 = f 40 ∧ f 40 = f 46) :=
    hf 34 (by decide) 40 (by decide) (by decide) (by decide)
  have e79 : ¬ (f 34 = f 41 ∧ f 41 = f 48) :=
    hf 34 (by decide) 41 (by decide) (by decide) (by decide)
  have e82 : ¬ (f 34 = f 58 ∧ f 58 = f 82) :=
    hf 34 (by decide) 58 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 35 = f 46 ∧ f 46 = f 57) :=
    hf 35 (by decide) 46 (by decide) (by decide) (by decide)
  have e86 : ¬ (f 35 = f 58 ∧ f 58 = f 81) :=
    hf 35 (by decide) 58 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 39 = f 40 ∧ f 40 = f 41) :=
    hf 39 (by decide) 40 (by decide) (by decide) (by decide)
  have e89 : ¬ (f 39 = f 54 ∧ f 54 = f 69) :=
    hf 39 (by decide) 54 (by decide) (by decide) (by decide)
  have e91 : ¬ (f 40 = f 44 ∧ f 44 = f 48) :=
    hf 40 (by decide) 44 (by decide) (by decide) (by decide)
  have e92 : ¬ (f 40 = f 47 ∧ f 47 = f 54) :=
    hf 40 (by decide) 47 (by decide) (by decide) (by decide)
  have e94 : ¬ (f 41 = f 44 ∧ f 44 = f 47) :=
    hf 41 (by decide) 44 (by decide) (by decide) (by decide)
  have e97 : ¬ (f 44 = f 46 ∧ f 46 = f 48) :=
    hf 44 (by decide) 46 (by decide) (by decide) (by decide)
  have e99 : ¬ (f 46 = f 47 ∧ f 47 = f 48) :=
    hf 46 (by decide) 47 (by decide) (by decide) (by decide)
  have e101 : ¬ (f 46 = f 69 ∧ f 69 = f 92) :=
    hf 46 (by decide) 69 (by decide) (by decide) (by decide)
  have e104 : ¬ (f 47 = f 58 ∧ f 58 = f 69) :=
    hf 47 (by decide) 58 (by decide) (by decide) (by decide)
  have e105 : ¬ (f 47 = f 69 ∧ f 69 = f 91) :=
    hf 47 (by decide) 69 (by decide) (by decide) (by decide)
  have e110 : ¬ (f 57 = f 69 ∧ f 69 = f 81) :=
    hf 57 (by decide) 69 (by decide) (by decide) (by decide)
  have e120 : ¬ (f 69 = f 82 ∧ f 82 = f 95) :=
    hf 69 (by decide) 82 (by decide) (by decide) (by decide)
  have e137 : ¬ (f 89 = f 92 ∧ f 92 = f 95) :=
    hf 89 (by decide) 92 (by decide) (by decide) (by decide)
  rcases colors2 (f 69) with h1 | h2
  ·
    have h3 : f 58 = 1 := (colors2 _).resolve_left (forbid1 e104 h0 h1)
    have h4 : f 91 = 1 := (colors2 _).resolve_left (forbid2 e105 h0 h1)
    rcases colors2 (f 46) with h5 | h6
    ·
      have h7 : f 48 = 1 := (colors2 _).resolve_left (forbid2 e99 h5 h0)
      have h8 : f 92 = 1 := (colors2 _).resolve_left (forbid2 e101 h5 h1)
      have h9 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e29 h7 h4)
      have h10 : f 26 = 1 := (colors2 _).resolve_left (forbid1 e26 h9 h0)
      have h11 : f 89 = 1 := (colors2 _).resolve_left (forbid2 e28 h9 h0)
      have h12 : f 95 = 0 := (colors2 _).resolve_right (forbid2 e137 h11 h8)
      have h14 : f 82 = 1 := (colors2 _).resolve_left (forbid1 e120 h1 h12)
      have h16 : f 14 = 0 := (colors2 _).resolve_right (forbid0 e50 h7 h14)
      have h17 : f 54 = 0 := (colors2 _).resolve_right (forbid1 e71 h10 h14)
      have h18 : f 34 = 0 := (colors2 _).resolve_right (forbid0 e82 h3 h14)
      exact e48 ⟨h16.trans h18.symm, h18.trans h17.symm⟩
    ·
      have h24 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e9 h6 h4)
      have h27 : f 35 = 1 := (colors2 _).resolve_left (forbid1 e6 h24 h1)
      have h32 : f 57 = 0 := (colors2 _).resolve_right (forbid2 e84 h27 h6)
      have h33 : f 81 = 0 := (colors2 _).resolve_right (forbid2 e86 h27 h3)
      exact e110 ⟨h32.trans h1.symm, h1.trans h33.symm⟩
  ·
    rcases colors2 (f 46) with h48 | h49
    ·
      have h50 : f 48 = 1 := (colors2 _).resolve_left (forbid2 e99 h48 h0)
      rcases colors2 (f 40) with h51 | h52
      ·
        have h53 : f 34 = 1 := (colors2 _).resolve_left (forbid0 e78 h51 h48)
        have h54 : f 54 = 1 := (colors2 _).resolve_left (forbid2 e92 h51 h0)
        have h56 : f 41 = 0 := (colors2 _).resolve_right (forbid1 e79 h53 h50)
        have h58 : f 39 = 0 := (colors2 _).resolve_right (forbid0 e89 h54 h2)
        exact e87 ⟨h58.trans h51.symm, h51.trans h56.symm⟩
      ·
        have h61 : f 32 = 0 := (colors2 _).resolve_right (forbid0 e74 h52 h50)
        have h62 : f 44 = 0 := (colors2 _).resolve_right (forbid1 e91 h52 h50)
        have h64 : f 39 = 1 := (colors2 _).resolve_left (forbid1 e73 h61 h48)
        have h65 : f 41 = 1 := (colors2 _).resolve_left (forbid0 e94 h62 h0)
        exact e87 ⟨h64.trans h52.symm, h52.trans h65.symm⟩
    ·
      have h68 : f 92 = 0 := (colors2 _).resolve_right (forbid2 e101 h49 h2)
      have h69 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e18 h0 h68)
      rcases colors2 (f 76) with h70 | h71
      ·
        have h72 : f 18 = 1 := (colors2 _).resolve_left (forbid0 e62 h0 h70)
        have h73 : f 34 = 0 := (colors2 _).resolve_right (forbid2 e15 h69 h72)
        have h74 : f 32 = 0 := (colors2 _).resolve_right (forbid1 e61 h72 h49)
        have h75 : f 54 = 1 := (colors2 _).resolve_left (forbid1 e75 h74 h70)
        have h76 : f 39 = 0 := (colors2 _).resolve_right (forbid0 e89 h75 h2)
        have h77 : f 44 = 1 := (colors2 _).resolve_left (forbid2 e77 h73 h76)
        have h78 : f 19 = 0 := (colors2 _).resolve_right (forbid0 e65 h77 h2)
        have h79 : f 48 = 0 := (colors2 _).resolve_right (forbid2 e97 h77 h49)
        have h80 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e31 h78 h74)
        have h81 : f 16 = 1 := (colors2 _).resolve_left (forbid0 e54 h74 h79)
        have h86 : f 82 = 0 := (colors2 _).resolve_right (forbid2 e36 h80 h77)
        have h88 : f 14 = 0 := (colors2 _).resolve_right (forbid0 e47 h81 h72)
        exact e50 ⟨h88.trans h79.symm, h79.trans h86.symm⟩
      ·
        have h98 : f 16 = 0 := (colors2 _).resolve_right (forbid0 e57 h49 h71)
        have h100 : f 78 = 1 := (colors2 _).resolve_left (forbid2 e58 h98 h0)
        have h101 : f 54 = 1 := (colors2 _).resolve_left (forbid1 e59 h98 h68)
        have h102 : f 40 = 0 := (colors2 _).resolve_right (forbid1 e17 h69 h100)
        have h103 : f 14 = 0 := (colors2 _).resolve_right (forbid0 e49 h49 h100)
        have h104 : f 32 = 0 := (colors2 _).resolve_right (forbid0 e75 h101 h71)
        have h105 : f 48 = 1 := (colors2 _).resolve_left (forbid2 e74 h104 h102)
        have h108 : f 18 = 1 := (colors2 _).resolve_left (forbid2 e47 h103 h98)
        exact e63 ⟨h108.trans h105.symm, h105.trans h100.symm⟩

theorem chromatic97 : Exact support97 3 :=
  exact_succ (k := 2) upper97 lower97
theorem first_class_size97 : (support97.filter (fun x => coloring97 x = 0)).card = 24 := by decide

#print axioms chromatic97
#print axioms first_class_size97

def support98 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 16, 17, 27, 28, 29, 32, 34, 35, 37, 44, 45, 46, 48, 49, 51, 52, 57, 59, 60, 72, 73, 78, 79, 80, 82, 83, 89, 90, 91, 93, 94, 96, 97, 98] : List ℕ).toFinset

def coloring98 (x : ℕ) : Fin 3 :=
  if (0x3600583001000600c30010066 : ℕ).testBit x then 0 else
  if (0x4080000000212102000008508 : ℕ).testBit x then 1 else 2

theorem upper98 : Colorable support98 3 :=
  Or.inr ⟨coloring98, by decide⟩

theorem lower98 : ¬ Colorable support98 2 := by
  apply noTwo_of_fixed 48 (by decide)
  intro f hf h0
  have e12 : ¬ (f 2 = f 6 ∧ f 6 = f 10) :=
    hf 2 (by decide) 6 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 2 = f 27 ∧ f 27 = f 52) :=
    hf 2 (by decide) 27 (by decide) (by decide) (by decide)
  have e19 : ¬ (f 2 = f 48 ∧ f 48 = f 94) :=
    hf 2 (by decide) 48 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 6 = f 8 ∧ f 8 = f 10) :=
    hf 6 (by decide) 8 (by decide) (by decide) (by decide)
  have e41 : ¬ (f 6 = f 27 ∧ f 27 = f 48) :=
    hf 6 (by decide) 27 (by decide) (by decide) (by decide)
  have e42 : ¬ (f 6 = f 29 ∧ f 29 = f 52) :=
    hf 6 (by decide) 29 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 6 = f 44 ∧ f 44 = f 82) :=
    hf 6 (by decide) 44 (by decide) (by decide) (by decide)
  have e49 : ¬ (f 8 = f 28 ∧ f 28 = f 48) :=
    hf 8 (by decide) 28 (by decide) (by decide) (by decide)
  have e63 : ¬ (f 10 = f 27 ∧ f 27 = f 44) :=
    hf 10 (by decide) 27 (by decide) (by decide) (by decide)
  have e64 : ¬ (f 10 = f 28 ∧ f 28 = f 46) :=
    hf 10 (by decide) 28 (by decide) (by decide) (by decide)
  have e65 : ¬ (f 10 = f 29 ∧ f 29 = f 48) :=
    hf 10 (by decide) 29 (by decide) (by decide) (by decide)
  have e69 : ¬ (f 10 = f 46 ∧ f 46 = f 82) :=
    hf 10 (by decide) 46 (by decide) (by decide) (by decide)
  have e70 : ¬ (f 10 = f 52 ∧ f 52 = f 94) :=
    hf 10 (by decide) 52 (by decide) (by decide) (by decide)
  have e97 : ¬ (f 29 = f 37 ∧ f 37 = f 45) :=
    hf 29 (by decide) 37 (by decide) (by decide) (by decide)
  have e98 : ¬ (f 29 = f 44 ∧ f 44 = f 59) :=
    hf 29 (by decide) 44 (by decide) (by decide) (by decide)
  have e109 : ¬ (f 37 = f 44 ∧ f 44 = f 51) :=
    hf 37 (by decide) 44 (by decide) (by decide) (by decide)
  have e110 : ¬ (f 37 = f 48 ∧ f 48 = f 59) :=
    hf 37 (by decide) 48 (by decide) (by decide) (by decide)
  have e113 : ¬ (f 44 = f 46 ∧ f 46 = f 48) :=
    hf 44 (by decide) 46 (by decide) (by decide) (by decide)
  have e114 : ¬ (f 44 = f 48 ∧ f 48 = f 52) :=
    hf 44 (by decide) 48 (by decide) (by decide) (by decide)
  have e116 : ¬ (f 45 = f 48 ∧ f 48 = f 51) :=
    hf 45 (by decide) 48 (by decide) (by decide) (by decide)
  rcases colors2 (f 44) with h1 | h2
  ·
    have h3 : f 46 = 1 := (colors2 _).resolve_left (forbid1 e113 h1 h0)
    have h4 : f 52 = 1 := (colors2 _).resolve_left (forbid2 e114 h1 h0)
    rcases colors2 (f 10) with h6 | h7
    ·
      have h8 : f 27 = 1 := (colors2 _).resolve_left (forbid1 e63 h6 h1)
      have h9 : f 29 = 1 := (colors2 _).resolve_left (forbid1 e65 h6 h0)
      have h11 : f 2 = 0 := (colors2 _).resolve_right (forbid0 e16 h8 h4)
      have h14 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e42 h9 h4)
      exact e12 ⟨h11.trans h14.symm, h14.trans h6.symm⟩
    ·
      have h16 : f 28 = 0 := (colors2 _).resolve_right (forbid1 e64 h7 h3)
      have h17 : f 82 = 0 := (colors2 _).resolve_right (forbid2 e69 h7 h3)
      have h19 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e49 h16 h0)
      have h21 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e43 h1 h17)
      exact e39 ⟨h21.trans h19.symm, h19.trans h7.symm⟩
  ·
    rcases colors2 (f 10) with h25 | h26
    ·
      have h27 : f 29 = 1 := (colors2 _).resolve_left (forbid1 e65 h25 h0)
      have h28 : f 59 = 0 := (colors2 _).resolve_right (forbid2 e98 h27 h2)
      have h29 : f 37 = 1 := (colors2 _).resolve_left (forbid0 e110 h0 h28)
      have h30 : f 45 = 0 := (colors2 _).resolve_right (forbid2 e97 h27 h29)
      have h31 : f 51 = 0 := (colors2 _).resolve_right (forbid2 e109 h29 h2)
      exact e116 ⟨h30.trans h0.symm, h0.trans h31.symm⟩
    ·
      have h33 : f 27 = 0 := (colors2 _).resolve_right (forbid1 e63 h26 h2)
      have h35 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e41 h33 h0)
      have h36 : f 2 = 0 := (colors2 _).resolve_right (forbid0 e12 h35 h26)
      have h40 : f 52 = 1 := (colors2 _).resolve_left (forbid2 e16 h36 h33)
      have h41 : f 94 = 1 := (colors2 _).resolve_left (forbid2 e19 h36 h0)
      exact e70 ⟨h26.trans h40.symm, h40.trans h41.symm⟩

theorem chromatic98 : Exact support98 3 :=
  exact_succ (k := 2) upper98 lower98
theorem first_class_size98 : (support98.filter (fun x => coloring98 x = 0)).card = 21 := by decide

#print axioms chromatic98
#print axioms first_class_size98

def support99 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 14, 15, 17, 18, 19, 23, 26, 28, 30, 31, 34, 36, 40, 47, 48, 49, 51, 52, 55, 56, 61, 69, 71, 75, 77, 78, 79, 84, 86, 87, 88, 92, 93, 94, 97, 98, 99] : List ℕ).toFinset

def coloring99 (x : ℕ) : Fin 3 :=
  if (0xa6100488000900114800cc148 : ℕ).testBit x then 0 else
  if (0x101020200109800004800200 : ℕ).testBit x then 1 else 2

theorem upper99 : Colorable support99 3 :=
  Or.inr ⟨coloring99, by decide⟩

theorem lower99 : ¬ Colorable support99 2 := by
  apply noTwo_of_fixed 51 (by decide)
  intro f hf h0
  have e64 : ¬ (f 15 = f 19 ∧ f 19 = f 23) :=
    hf 15 (by decide) 19 (by decide) (by decide) (by decide)
  have e67 : ¬ (f 15 = f 47 ∧ f 47 = f 79) :=
    hf 15 (by decide) 47 (by decide) (by decide) (by decide)
  have e68 : ¬ (f 15 = f 51 ∧ f 51 = f 87) :=
    hf 15 (by decide) 51 (by decide) (by decide) (by decide)
  have e88 : ¬ (f 19 = f 49 ∧ f 49 = f 79) :=
    hf 19 (by decide) 49 (by decide) (by decide) (by decide)
  have e91 : ¬ (f 23 = f 47 ∧ f 47 = f 71) :=
    hf 23 (by decide) 47 (by decide) (by decide) (by decide)
  have e92 : ¬ (f 23 = f 49 ∧ f 49 = f 75) :=
    hf 23 (by decide) 49 (by decide) (by decide) (by decide)
  have e93 : ¬ (f 23 = f 51 ∧ f 51 = f 79) :=
    hf 23 (by decide) 51 (by decide) (by decide) (by decide)
  have e95 : ¬ (f 23 = f 61 ∧ f 61 = f 99) :=
    hf 23 (by decide) 61 (by decide) (by decide) (by decide)
  have e117 : ¬ (f 47 = f 49 ∧ f 49 = f 51) :=
    hf 47 (by decide) 49 (by decide) (by decide) (by decide)
  have e118 : ¬ (f 47 = f 51 ∧ f 51 = f 55) :=
    hf 47 (by decide) 51 (by decide) (by decide) (by decide)
  have e119 : ¬ (f 47 = f 61 ∧ f 61 = f 75) :=
    hf 47 (by decide) 61 (by decide) (by decide) (by decide)
  have e123 : ¬ (f 49 = f 55 ∧ f 55 = f 61) :=
    hf 49 (by decide) 55 (by decide) (by decide) (by decide)
  have e126 : ¬ (f 51 = f 61 ∧ f 61 = f 71) :=
    hf 51 (by decide) 61 (by decide) (by decide) (by decide)
  have e128 : ¬ (f 51 = f 75 ∧ f 75 = f 99) :=
    hf 51 (by decide) 75 (by decide) (by decide) (by decide)
  have e141 : ¬ (f 71 = f 75 ∧ f 75 = f 79) :=
    hf 71 (by decide) 75 (by decide) (by decide) (by decide)
  have e142 : ¬ (f 71 = f 79 ∧ f 79 = f 87) :=
    hf 71 (by decide) 79 (by decide) (by decide) (by decide)
  rcases colors2 (f 47) with h1 | h2
  ·
    have h3 : f 49 = 1 := (colors2 _).resolve_left (forbid1 e117 h1 h0)
    have h4 : f 55 = 1 := (colors2 _).resolve_left (forbid2 e118 h1 h0)
    have h6 : f 61 = 0 := (colors2 _).resolve_right (forbid2 e123 h3 h4)
    have h7 : f 75 = 1 := (colors2 _).resolve_left (forbid2 e119 h1 h6)
    have h9 : f 71 = 1 := (colors2 _).resolve_left (forbid2 e126 h0 h6)
    have h10 : f 23 = 0 := (colors2 _).resolve_right (forbid0 e92 h3 h7)
    have h12 : f 79 = 0 := (colors2 _).resolve_right (forbid2 e141 h9 h7)
    exact e93 ⟨h10.trans h0.symm, h0.trans h12.symm⟩
  ·
    rcases colors2 (f 61) with h16 | h17
    ·
      have h19 : f 71 = 1 := (colors2 _).resolve_left (forbid2 e126 h0 h16)
      have h21 : f 23 = 0 := (colors2 _).resolve_right (forbid0 e91 h2 h19)
      have h23 : f 79 = 1 := (colors2 _).resolve_left (forbid2 e93 h21 h0)
      have h26 : f 15 = 0 := (colors2 _).resolve_right (forbid0 e67 h2 h23)
      have h28 : f 87 = 0 := (colors2 _).resolve_right (forbid2 e142 h19 h23)
      exact e68 ⟨h26.trans h0.symm, h0.trans h28.symm⟩
    ·
      have h33 : f 75 = 0 := (colors2 _).resolve_right (forbid2 e119 h2 h17)
      have h34 : f 99 = 1 := (colors2 _).resolve_left (forbid2 e128 h0 h33)
      have h35 : f 23 = 0 := (colors2 _).resolve_right (forbid0 e95 h17 h34)
      have h36 : f 49 = 1 := (colors2 _).resolve_left (forbid1 e92 h35 h33)
      have h37 : f 79 = 1 := (colors2 _).resolve_left (forbid2 e93 h35 h0)
      have h38 : f 19 = 0 := (colors2 _).resolve_right (forbid0 e88 h36 h37)
      have h41 : f 15 = 0 := (colors2 _).resolve_right (forbid0 e67 h2 h37)
      exact e64 ⟨h41.trans h38.symm, h38.trans h35.symm⟩

theorem chromatic99 : Exact support99 3 :=
  exact_succ (k := 2) upper99 lower99
theorem first_class_size99 : (support99.filter (fun x => coloring99 x = 0)).card = 21 := by decide

#print axioms chromatic99
#print axioms first_class_size99

def support100 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 16, 18, 19, 24, 25, 27, 34, 41, 42, 44, 45, 47, 51, 52, 53, 55, 56, 58, 62, 64, 73, 74, 76, 80, 81, 83, 85, 89, 91, 92, 94, 95, 96, 99, 100] : List ℕ).toFinset

def coloring100 (x : ℕ) : Fin 3 :=
  if (0x105a091201410084000a098640 : ℕ).testBit x then 0 else
  if (0x80200000009802040104010a : ℕ).testBit x then 1 else 2

theorem upper100 : Colorable support100 3 :=
  Or.inr ⟨coloring100, by decide⟩

theorem lower100 : ¬ Colorable support100 2 := by
  apply noTwo_of_fixed 52 (by decide)
  intro f hf h0
  have e5 : ¬ (f 1 = f 24 ∧ f 24 = f 47) :=
    hf 1 (by decide) 24 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 1 = f 41 ∧ f 41 = f 81) :=
    hf 1 (by decide) 41 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 6 = f 24 ∧ f 24 = f 42) :=
    hf 6 (by decide) 24 (by decide) (by decide) (by decide)
  have e41 : ¬ (f 6 = f 34 ∧ f 34 = f 62) :=
    hf 6 (by decide) 34 (by decide) (by decide) (by decide)
  have e46 : ¬ (f 8 = f 16 ∧ f 16 = f 24) :=
    hf 8 (by decide) 16 (by decide) (by decide) (by decide)
  have e50 : ¬ (f 8 = f 44 ∧ f 44 = f 80) :=
    hf 8 (by decide) 44 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 10 = f 34 ∧ f 34 = f 58) :=
    hf 10 (by decide) 34 (by decide) (by decide) (by decide)
  have e65 : ¬ (f 10 = f 52 ∧ f 52 = f 94) :=
    hf 10 (by decide) 52 (by decide) (by decide) (by decide)
  have e74 : ¬ (f 16 = f 34 ∧ f 34 = f 52) :=
    hf 16 (by decide) 34 (by decide) (by decide) (by decide)
  have e76 : ¬ (f 16 = f 55 ∧ f 55 = f 94) :=
    hf 16 (by decide) 55 (by decide) (by decide) (by decide)
  have e78 : ¬ (f 16 = f 58 ∧ f 58 = f 100) :=
    hf 16 (by decide) 58 (by decide) (by decide) (by decide)
  have e79 : ¬ (f 18 = f 41 ∧ f 41 = f 64) :=
    hf 18 (by decide) 41 (by decide) (by decide) (by decide)
  have e80 : ¬ (f 18 = f 47 ∧ f 47 = f 76) :=
    hf 18 (by decide) 47 (by decide) (by decide) (by decide)
  have e86 : ¬ (f 24 = f 34 ∧ f 34 = f 44) :=
    hf 24 (by decide) 34 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 24 = f 41 ∧ f 41 = f 58) :=
    hf 24 (by decide) 41 (by decide) (by decide) (by decide)
  have e88 : ¬ (f 24 = f 44 ∧ f 44 = f 64) :=
    hf 24 (by decide) 44 (by decide) (by decide) (by decide)
  have e89 : ¬ (f 24 = f 52 ∧ f 52 = f 80) :=
    hf 24 (by decide) 52 (by decide) (by decide) (by decide)
  have e91 : ¬ (f 24 = f 62 ∧ f 62 = f 100) :=
    hf 24 (by decide) 62 (by decide) (by decide) (by decide)
  have e103 : ¬ (f 34 = f 64 ∧ f 64 = f 94) :=
    hf 34 (by decide) 64 (by decide) (by decide) (by decide)
  have e104 : ¬ (f 41 = f 44 ∧ f 44 = f 47) :=
    hf 41 (by decide) 44 (by decide) (by decide) (by decide)
  have e105 : ¬ (f 41 = f 47 ∧ f 47 = f 53) :=
    hf 41 (by decide) 47 (by decide) (by decide) (by decide)
  have e107 : ¬ (f 42 = f 47 ∧ f 47 = f 52) :=
    hf 42 (by decide) 47 (by decide) (by decide) (by decide)
  have e112 : ¬ (f 44 = f 53 ∧ f 53 = f 62) :=
    hf 44 (by decide) 53 (by decide) (by decide) (by decide)
  have e113 : ¬ (f 44 = f 62 ∧ f 62 = f 80) :=
    hf 44 (by decide) 62 (by decide) (by decide) (by decide)
  have e116 : ¬ (f 47 = f 64 ∧ f 64 = f 81) :=
    hf 47 (by decide) 64 (by decide) (by decide) (by decide)
  have e122 : ¬ (f 52 = f 55 ∧ f 55 = f 58) :=
    hf 52 (by decide) 55 (by decide) (by decide) (by decide)
  have e123 : ¬ (f 52 = f 58 ∧ f 58 = f 64) :=
    hf 52 (by decide) 58 (by decide) (by decide) (by decide)
  have e124 : ¬ (f 52 = f 64 ∧ f 64 = f 76) :=
    hf 52 (by decide) 64 (by decide) (by decide) (by decide)
  have e125 : ¬ (f 52 = f 73 ∧ f 73 = f 94) :=
    hf 52 (by decide) 73 (by decide) (by decide) (by decide)
  have e130 : ¬ (f 55 = f 64 ∧ f 64 = f 73) :=
    hf 55 (by decide) 64 (by decide) (by decide) (by decide)
  rcases colors2 (f 58) with h1 | h2
  ·
    have h3 : f 55 = 1 := (colors2 _).resolve_left (forbid1 e122 h0 h1)
    have h4 : f 64 = 1 := (colors2 _).resolve_left (forbid2 e123 h0 h1)
    have h5 : f 73 = 0 := (colors2 _).resolve_right (forbid2 e130 h3 h4)
    have h6 : f 94 = 1 := (colors2 _).resolve_left (forbid2 e125 h0 h5)
    have h7 : f 16 = 0 := (colors2 _).resolve_right (forbid0 e76 h3 h6)
    have h8 : f 34 = 0 := (colors2 _).resolve_right (forbid0 e103 h4 h6)
    exact e74 ⟨h7.trans h8.symm, h8.trans h0.symm⟩
  ·
    rcases colors2 (f 24) with h10 | h11
    ·
      have h12 : f 80 = 1 := (colors2 _).resolve_left (forbid2 e89 h10 h0)
      rcases colors2 (f 44) with h13 | h14
      ·
        have h15 : f 34 = 1 := (colors2 _).resolve_left (forbid1 e86 h10 h13)
        have h16 : f 64 = 1 := (colors2 _).resolve_left (forbid2 e88 h10 h13)
        have h17 : f 10 = 0 := (colors2 _).resolve_right (forbid0 e61 h15 h2)
        have h18 : f 94 = 0 := (colors2 _).resolve_right (forbid2 e103 h15 h16)
        exact e65 ⟨h17.trans h0.symm, h0.trans h18.symm⟩
      ·
        have h21 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e50 h14 h12)
        have h23 : f 62 = 0 := (colors2 _).resolve_right (forbid1 e113 h14 h12)
        have h24 : f 16 = 1 := (colors2 _).resolve_left (forbid1 e46 h21 h10)
        have h29 : f 100 = 1 := (colors2 _).resolve_left (forbid2 e91 h10 h23)
        exact e78 ⟨h24.trans h2.symm, h2.trans h29.symm⟩
    ·
      have h33 : f 41 = 0 := (colors2 _).resolve_right (forbid1 e87 h11 h2)
      rcases colors2 (f 47) with h35 | h36
      ·
        have h38 : f 44 = 1 := (colors2 _).resolve_left (forbid1 e104 h33 h35)
        have h39 : f 53 = 1 := (colors2 _).resolve_left (forbid2 e105 h33 h35)
        have h40 : f 42 = 1 := (colors2 _).resolve_left (forbid0 e107 h35 h0)
        have h41 : f 34 = 0 := (colors2 _).resolve_right (forbid1 e86 h11 h38)
        have h44 : f 62 = 0 := (colors2 _).resolve_right (forbid2 e112 h38 h39)
        have h45 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e39 h11 h40)
        exact e41 ⟨h45.trans h41.symm, h41.trans h44.symm⟩
      ·
        have h47 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e5 h11 h36)
        have h48 : f 81 = 1 := (colors2 _).resolve_left (forbid2 e7 h47 h33)
        have h49 : f 64 = 0 := (colors2 _).resolve_right (forbid1 e116 h36 h48)
        have h50 : f 18 = 1 := (colors2 _).resolve_left (forbid0 e79 h33 h49)
        have h51 : f 76 = 1 := (colors2 _).resolve_left (forbid2 e124 h0 h49)
        exact e80 ⟨h50.trans h36.symm, h36.trans h51.symm⟩

theorem chromatic100 : Exact support100 3 :=
  exact_succ (k := 2) upper100 lower100
theorem first_class_size100 : (support100.filter (fun x => coloring100 x = 0)).card = 22 := by decide

#print axioms chromatic100
#print axioms first_class_size100

def support101 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 12, 13, 14, 16, 17, 19, 23, 24, 25, 27, 39, 43, 44, 46, 47, 48, 52, 54, 55, 57, 58, 60, 74, 75, 76, 78, 79, 81, 85, 86, 87, 89, 90, 94, 96, 97, 99, 100, 101] : List ℕ).toFinset

def coloring101 (x : ℕ) : Fin 3 :=
  if (0x1a0460c40010400880080a606c : ℕ).testBit x then 0 else
  if (0x20028018000411800002810102 : ℕ).testBit x then 1 else 2

theorem upper101 : Colorable support101 3 :=
  Or.inr ⟨coloring101, by decide⟩

theorem lower101 : ¬ Colorable support101 2 := by
  apply noTwo_of_fixed 52 (by decide)
  intro f hf h0
  have e0 : ¬ (f 1 = f 2 ∧ f 2 = f 3) :=
    hf 1 (by decide) 2 (by decide) (by decide) (by decide)
  have e3 : ¬ (f 1 = f 13 ∧ f 13 = f 25) :=
    hf 1 (by decide) 13 (by decide) (by decide) (by decide)
  have e8 : ¬ (f 2 = f 5 ∧ f 5 = f 8) :=
    hf 2 (by decide) 5 (by decide) (by decide) (by decide)
  have e9 : ¬ (f 2 = f 8 ∧ f 8 = f 14) :=
    hf 2 (by decide) 8 (by decide) (by decide) (by decide)
  have e10 : ¬ (f 2 = f 13 ∧ f 13 = f 24) :=
    hf 2 (by decide) 13 (by decide) (by decide) (by decide)
  have e11 : ¬ (f 2 = f 23 ∧ f 23 = f 44) :=
    hf 2 (by decide) 23 (by decide) (by decide) (by decide)
  have e12 : ¬ (f 2 = f 24 ∧ f 24 = f 46) :=
    hf 2 (by decide) 24 (by decide) (by decide) (by decide)
  have e14 : ¬ (f 2 = f 27 ∧ f 27 = f 52) :=
    hf 2 (by decide) 27 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 2 = f 44 ∧ f 44 = f 86) :=
    hf 2 (by decide) 44 (by decide) (by decide) (by decide)
  have e17 : ¬ (f 2 = f 46 ∧ f 46 = f 90) :=
    hf 2 (by decide) 46 (by decide) (by decide) (by decide)
  have e20 : ¬ (f 3 = f 13 ∧ f 13 = f 23) :=
    hf 3 (by decide) 13 (by decide) (by decide) (by decide)
  have e23 : ¬ (f 3 = f 25 ∧ f 25 = f 47) :=
    hf 3 (by decide) 25 (by decide) (by decide) (by decide)
  have e26 : ¬ (f 3 = f 46 ∧ f 46 = f 89) :=
    hf 3 (by decide) 46 (by decide) (by decide) (by decide)
  have e29 : ¬ (f 5 = f 14 ∧ f 14 = f 23) :=
    hf 5 (by decide) 14 (by decide) (by decide) (by decide)
  have e33 : ¬ (f 5 = f 46 ∧ f 46 = f 87) :=
    hf 5 (by decide) 46 (by decide) (by decide) (by decide)
  have e36 : ¬ (f 6 = f 25 ∧ f 25 = f 44) :=
    hf 6 (by decide) 25 (by decide) (by decide) (by decide)
  have e38 : ¬ (f 6 = f 46 ∧ f 46 = f 86) :=
    hf 6 (by decide) 46 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 6 = f 48 ∧ f 48 = f 90) :=
    hf 6 (by decide) 48 (by decide) (by decide) (by decide)
  have e40 : ¬ (f 8 = f 12 ∧ f 12 = f 16) :=
    hf 8 (by decide) 12 (by decide) (by decide) (by decide)
  have e42 : ¬ (f 8 = f 27 ∧ f 27 = f 46) :=
    hf 8 (by decide) 27 (by decide) (by decide) (by decide)
  have e45 : ¬ (f 8 = f 52 ∧ f 52 = f 96) :=
    hf 8 (by decide) 52 (by decide) (by decide) (by decide)
  have e51 : ¬ (f 12 = f 54 ∧ f 54 = f 96) :=
    hf 12 (by decide) 54 (by decide) (by decide) (by decide)
  have e64 : ¬ (f 14 = f 55 ∧ f 55 = f 96) :=
    hf 14 (by decide) 55 (by decide) (by decide) (by decide)
  have e66 : ¬ (f 16 = f 46 ∧ f 46 = f 76) :=
    hf 16 (by decide) 46 (by decide) (by decide) (by decide)
  have e81 : ¬ (f 23 = f 24 ∧ f 24 = f 25) :=
    hf 23 (by decide) 24 (by decide) (by decide) (by decide)
  have e86 : ¬ (f 23 = f 55 ∧ f 55 = f 87) :=
    hf 23 (by decide) 55 (by decide) (by decide) (by decide)
  have e88 : ¬ (f 24 = f 39 ∧ f 39 = f 54) :=
    hf 24 (by decide) 39 (by decide) (by decide) (by decide)
  have e90 : ¬ (f 24 = f 57 ∧ f 57 = f 90) :=
    hf 24 (by decide) 57 (by decide) (by decide) (by decide)
  have e91 : ¬ (f 24 = f 60 ∧ f 60 = f 96) :=
    hf 24 (by decide) 60 (by decide) (by decide) (by decide)
  have e94 : ¬ (f 25 = f 57 ∧ f 57 = f 89) :=
    hf 25 (by decide) 57 (by decide) (by decide) (by decide)
  have e97 : ¬ (f 27 = f 58 ∧ f 58 = f 89) :=
    hf 27 (by decide) 58 (by decide) (by decide) (by decide)
  have e100 : ¬ (f 39 = f 48 ∧ f 48 = f 57) :=
    hf 39 (by decide) 48 (by decide) (by decide) (by decide)
  have e102 : ¬ (f 39 = f 60 ∧ f 60 = f 81) :=
    hf 39 (by decide) 60 (by decide) (by decide) (by decide)
  have e103 : ¬ (f 44 = f 46 ∧ f 46 = f 48) :=
    hf 44 (by decide) 46 (by decide) (by decide) (by decide)
  have e104 : ¬ (f 44 = f 48 ∧ f 48 = f 52) :=
    hf 44 (by decide) 48 (by decide) (by decide) (by decide)
  have e105 : ¬ (f 44 = f 52 ∧ f 52 = f 60) :=
    hf 44 (by decide) 52 (by decide) (by decide) (by decide)
  have e108 : ¬ (f 46 = f 52 ∧ f 52 = f 58) :=
    hf 46 (by decide) 52 (by decide) (by decide) (by decide)
  have e109 : ¬ (f 46 = f 60 ∧ f 60 = f 74) :=
    hf 46 (by decide) 60 (by decide) (by decide) (by decide)
  have e110 : ¬ (f 47 = f 52 ∧ f 52 = f 57) :=
    hf 47 (by decide) 52 (by decide) (by decide) (by decide)
  have e112 : ¬ (f 48 = f 54 ∧ f 54 = f 60) :=
    hf 48 (by decide) 54 (by decide) (by decide) (by decide)
  have e115 : ¬ (f 52 = f 74 ∧ f 74 = f 96) :=
    hf 52 (by decide) 74 (by decide) (by decide) (by decide)
  have e119 : ¬ (f 54 = f 75 ∧ f 75 = f 96) :=
    hf 54 (by decide) 75 (by decide) (by decide) (by decide)
  have e127 : ¬ (f 60 = f 75 ∧ f 75 = f 90) :=
    hf 60 (by decide) 75 (by decide) (by decide) (by decide)
  have e128 : ¬ (f 60 = f 78 ∧ f 78 = f 96) :=
    hf 60 (by decide) 78 (by decide) (by decide) (by decide)
  have e129 : ¬ (f 74 = f 75 ∧ f 75 = f 76) :=
    hf 74 (by decide) 75 (by decide) (by decide) (by decide)
  have e133 : ¬ (f 75 = f 78 ∧ f 78 = f 81) :=
    hf 75 (by decide) 78 (by decide) (by decide) (by decide)
  rcases colors2 (f 44) with h1 | h2
  ·
    have h3 : f 48 = 1 := (colors2 _).resolve_left (forbid1 e104 h1 h0)
    have h4 : f 60 = 1 := (colors2 _).resolve_left (forbid2 e105 h1 h0)
    have h5 : f 54 = 0 := (colors2 _).resolve_right (forbid1 e112 h3 h4)
    rcases colors2 (f 96) with h6 | h7
    ·
      have h8 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e45 h0 h6)
      have h9 : f 12 = 1 := (colors2 _).resolve_left (forbid0 e51 h5 h6)
      have h10 : f 74 = 1 := (colors2 _).resolve_left (forbid1 e115 h0 h6)
      have h11 : f 75 = 1 := (colors2 _).resolve_left (forbid1 e119 h5 h6)
      have h12 : f 16 = 0 := (colors2 _).resolve_right (forbid2 e40 h8 h9)
      have h14 : f 46 = 0 := (colors2 _).resolve_right (forbid0 e109 h4 h10)
      have h16 : f 76 = 0 := (colors2 _).resolve_right (forbid2 e129 h10 h11)
      exact e66 ⟨h12.trans h14.symm, h14.trans h16.symm⟩
    ·
      have h18 : f 24 = 0 := (colors2 _).resolve_right (forbid0 e91 h4 h7)
      have h19 : f 78 = 0 := (colors2 _).resolve_right (forbid1 e128 h4 h7)
      have h20 : f 39 = 1 := (colors2 _).resolve_left (forbid1 e88 h18 h5)
      have h21 : f 57 = 0 := (colors2 _).resolve_right (forbid2 e100 h20 h3)
      have h22 : f 81 = 0 := (colors2 _).resolve_right (forbid2 e102 h20 h4)
      have h23 : f 90 = 1 := (colors2 _).resolve_left (forbid2 e90 h18 h21)
      have h28 : f 75 = 1 := (colors2 _).resolve_left (forbid0 e133 h19 h22)
      exact e127 ⟨h4.trans h28.symm, h28.trans h23.symm⟩
  ·
    rcases colors2 (f 2) with h30 | h31
    ·
      have h32 : f 27 = 1 := (colors2 _).resolve_left (forbid1 e14 h30 h0)
      rcases colors2 (f 46) with h33 | h34
      ·
        have h35 : f 24 = 1 := (colors2 _).resolve_left (forbid1 e12 h30 h33)
        have h36 : f 90 = 1 := (colors2 _).resolve_left (forbid2 e17 h30 h33)
        have h37 : f 58 = 1 := (colors2 _).resolve_left (forbid2 e108 h33 h0)
        have h38 : f 57 = 0 := (colors2 _).resolve_right (forbid1 e90 h35 h36)
        have h40 : f 89 = 0 := (colors2 _).resolve_right (forbid2 e97 h32 h37)
        have h41 : f 25 = 1 := (colors2 _).resolve_left (forbid0 e94 h38 h40)
        have h42 : f 47 = 1 := (colors2 _).resolve_left (forbid0 e110 h0 h38)
        have h45 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e26 h33 h40)
        exact e23 ⟨h45.trans h41.symm, h41.trans h42.symm⟩
      ·
        have h47 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e42 h32 h34)
        have h49 : f 5 = 1 := (colors2 _).resolve_left (forbid1 e8 h30 h47)
        have h50 : f 14 = 1 := (colors2 _).resolve_left (forbid2 e9 h30 h47)
        have h51 : f 96 = 1 := (colors2 _).resolve_left (forbid2 e45 h47 h0)
        have h54 : f 23 = 0 := (colors2 _).resolve_right (forbid2 e29 h49 h50)
        have h56 : f 87 = 0 := (colors2 _).resolve_right (forbid2 e33 h49 h34)
        have h62 : f 55 = 0 := (colors2 _).resolve_right (forbid1 e64 h50 h51)
        exact e86 ⟨h54.trans h62.symm, h62.trans h56.symm⟩
    ·
      have h70 : f 23 = 0 := (colors2 _).resolve_right (forbid1 e11 h31 h2)
      have h71 : f 86 = 0 := (colors2 _).resolve_right (forbid2 e16 h31 h2)
      rcases colors2 (f 46) with h73 | h74
      ·
        have h75 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e38 h73 h71)
        have h77 : f 25 = 0 := (colors2 _).resolve_right (forbid1 e36 h75 h2)
        have h78 : f 24 = 1 := (colors2 _).resolve_left (forbid1 e81 h70 h77)
        have h81 : f 13 = 0 := (colors2 _).resolve_right (forbid1 e10 h31 h78)
        have h86 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e3 h81 h77)
        have h87 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e20 h81 h70)
        exact e0 ⟨h86.trans h31.symm, h31.trans h87.symm⟩
      ·
        have h97 : f 24 = 0 := (colors2 _).resolve_right (forbid1 e12 h31 h74)
        have h98 : f 90 = 0 := (colors2 _).resolve_right (forbid2 e17 h31 h74)
        have h99 : f 48 = 0 := (colors2 _).resolve_right (forbid2 e103 h2 h74)
        have h100 : f 25 = 1 := (colors2 _).resolve_left (forbid2 e81 h70 h97)
        have h103 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e39 h99 h98)
        exact e36 ⟨h103.trans h100.symm, h100.trans h2.symm⟩

theorem chromatic101 : Exact support101 3 :=
  exact_succ (k := 2) upper101 lower101
theorem first_class_size101 : (support101.filter (fun x => coloring101 x = 0)).card = 22 := by decide

#print axioms chromatic101
#print axioms first_class_size101

def support102 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 14, 16, 17, 19, 22, 26, 29, 32, 34, 37, 40, 44, 46, 49, 50, 51, 53, 54, 56, 57, 67, 70, 73, 75, 78, 79, 81, 82, 87, 88, 90, 91, 92, 96, 98, 99, 101, 102] : List ℕ).toFinset

def coloring102 (x : ℕ) : Fin 3 :=
  if (0x6500868048004c012000434328 : ℕ).testBit x then 0 else
  if (0x8140008000320400500000042 : ℕ).testBit x then 1 else 2

theorem upper102 : Colorable support102 3 :=
  Or.inr ⟨coloring102, by decide⟩

theorem lower102 : ¬ Colorable support102 2 := by
  apply noTwo_of_fixed 49 (by decide)
  intro f hf h0
  have e2 : ¬ (f 1 = f 5 ∧ f 5 = f 9) :=
    hf 1 (by decide) 5 (by decide) (by decide) (by decide)
  have e3 : ¬ (f 1 = f 9 ∧ f 9 = f 17) :=
    hf 1 (by decide) 9 (by decide) (by decide) (by decide)
  have e5 : ¬ (f 1 = f 26 ∧ f 26 = f 51) :=
    hf 1 (by decide) 26 (by decide) (by decide) (by decide)
  have e6 : ¬ (f 1 = f 29 ∧ f 29 = f 57) :=
    hf 1 (by decide) 29 (by decide) (by decide) (by decide)
  have e8 : ¬ (f 1 = f 37 ∧ f 37 = f 73) :=
    hf 1 (by decide) 37 (by decide) (by decide) (by decide)
  have e9 : ¬ (f 1 = f 40 ∧ f 40 = f 79) :=
    hf 1 (by decide) 40 (by decide) (by decide) (by decide)
  have e13 : ¬ (f 1 = f 51 ∧ f 51 = f 101) :=
    hf 1 (by decide) 51 (by decide) (by decide) (by decide)
  have e29 : ¬ (f 5 = f 17 ∧ f 17 = f 29) :=
    hf 5 (by decide) 17 (by decide) (by decide) (by decide)
  have e51 : ¬ (f 9 = f 29 ∧ f 29 = f 49) :=
    hf 9 (by decide) 29 (by decide) (by decide) (by decide)
  have e52 : ¬ (f 9 = f 44 ∧ f 44 = f 79) :=
    hf 9 (by decide) 44 (by decide) (by decide) (by decide)
  have e56 : ¬ (f 14 = f 32 ∧ f 32 = f 50) :=
    hf 14 (by decide) 32 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 14 = f 51 ∧ f 51 = f 88) :=
    hf 14 (by decide) 51 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 26 = f 40 ∧ f 40 = f 54) :=
    hf 26 (by decide) 40 (by decide) (by decide) (by decide)
  have e85 : ¬ (f 26 = f 54 ∧ f 54 = f 82) :=
    hf 26 (by decide) 54 (by decide) (by decide) (by decide)
  have e86 : ¬ (f 26 = f 57 ∧ f 57 = f 88) :=
    hf 26 (by decide) 57 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 29 = f 40 ∧ f 40 = f 51) :=
    hf 29 (by decide) 40 (by decide) (by decide) (by decide)
  have e88 : ¬ (f 29 = f 51 ∧ f 51 = f 73) :=
    hf 29 (by decide) 51 (by decide) (by decide) (by decide)
  have e89 : ¬ (f 29 = f 54 ∧ f 54 = f 79) :=
    hf 29 (by decide) 54 (by decide) (by decide) (by decide)
  have e91 : ¬ (f 32 = f 51 ∧ f 51 = f 70) :=
    hf 32 (by decide) 51 (by decide) (by decide) (by decide)
  have e92 : ¬ (f 32 = f 57 ∧ f 57 = f 82) :=
    hf 32 (by decide) 57 (by decide) (by decide) (by decide)
  have e98 : ¬ (f 37 = f 44 ∧ f 44 = f 51) :=
    hf 37 (by decide) 44 (by decide) (by decide) (by decide)
  have e100 : ¬ (f 44 = f 49 ∧ f 49 = f 54) :=
    hf 44 (by decide) 49 (by decide) (by decide) (by decide)
  have e102 : ¬ (f 44 = f 57 ∧ f 57 = f 70) :=
    hf 44 (by decide) 57 (by decide) (by decide) (by decide)
  have e106 : ¬ (f 46 = f 50 ∧ f 50 = f 54) :=
    hf 46 (by decide) 50 (by decide) (by decide) (by decide)
  have e107 : ¬ (f 46 = f 51 ∧ f 51 = f 56) :=
    hf 46 (by decide) 51 (by decide) (by decide) (by decide)
  have e109 : ¬ (f 49 = f 50 ∧ f 50 = f 51) :=
    hf 49 (by decide) 50 (by decide) (by decide) (by decide)
  have e110 : ¬ (f 49 = f 51 ∧ f 51 = f 53) :=
    hf 49 (by decide) 51 (by decide) (by decide) (by decide)
  have e114 : ¬ (f 50 = f 53 ∧ f 53 = f 56) :=
    hf 50 (by decide) 53 (by decide) (by decide) (by decide)
  have e117 : ¬ (f 51 = f 54 ∧ f 54 = f 57) :=
    hf 51 (by decide) 54 (by decide) (by decide) (by decide)
  have e128 : ¬ (f 57 = f 79 ∧ f 79 = f 101) :=
    hf 57 (by decide) 79 (by decide) (by decide) (by decide)
  rcases colors2 (f 51) with h1 | h2
  ·
    have h3 : f 50 = 1 := (colors2 _).resolve_left (forbid1 e109 h0 h1)
    have h4 : f 53 = 1 := (colors2 _).resolve_left (forbid2 e110 h0 h1)
    have h5 : f 56 = 0 := (colors2 _).resolve_right (forbid2 e114 h3 h4)
    have h6 : f 46 = 1 := (colors2 _).resolve_left (forbid0 e107 h1 h5)
    have h7 : f 54 = 0 := (colors2 _).resolve_right (forbid2 e106 h6 h3)
    have h8 : f 44 = 1 := (colors2 _).resolve_left (forbid0 e100 h0 h7)
    have h9 : f 57 = 1 := (colors2 _).resolve_left (forbid2 e117 h1 h7)
    have h10 : f 70 = 0 := (colors2 _).resolve_right (forbid2 e102 h8 h9)
    have h11 : f 32 = 1 := (colors2 _).resolve_left (forbid0 e91 h1 h10)
    have h13 : f 14 = 0 := (colors2 _).resolve_right (forbid0 e56 h11 h3)
    have h14 : f 82 = 0 := (colors2 _).resolve_right (forbid2 e92 h11 h9)
    have h19 : f 88 = 1 := (colors2 _).resolve_left (forbid2 e59 h13 h1)
    have h22 : f 26 = 1 := (colors2 _).resolve_left (forbid0 e85 h7 h14)
    exact e86 ⟨h22.trans h9.symm, h9.trans h19.symm⟩
  ·
    rcases colors2 (f 29) with h34 | h35
    ·
      have h36 : f 9 = 1 := (colors2 _).resolve_left (forbid0 e51 h34 h0)
      rcases colors2 (f 1) with h37 | h38
      ·
        have h39 : f 57 = 1 := (colors2 _).resolve_left (forbid2 e6 h37 h34)
        have h40 : f 54 = 0 := (colors2 _).resolve_right (forbid1 e117 h2 h39)
        have h41 : f 79 = 1 := (colors2 _).resolve_left (forbid2 e89 h34 h40)
        have h42 : f 44 = 1 := (colors2 _).resolve_left (forbid0 e100 h0 h40)
        exact e52 ⟨h36.trans h42.symm, h42.trans h41.symm⟩
      ·
        have h43 : f 5 = 0 := (colors2 _).resolve_right (forbid1 e2 h38 h36)
        have h44 : f 17 = 0 := (colors2 _).resolve_right (forbid2 e3 h38 h36)
        exact e29 ⟨h43.trans h44.symm, h44.trans h34.symm⟩
    ·
      have h47 : f 40 = 0 := (colors2 _).resolve_right (forbid1 e87 h35 h2)
      have h48 : f 73 = 0 := (colors2 _).resolve_right (forbid2 e88 h35 h2)
      rcases colors2 (f 54) with h49 | h50
      ·
        have h51 : f 26 = 1 := (colors2 _).resolve_left (forbid0 e84 h47 h49)
        have h52 : f 44 = 1 := (colors2 _).resolve_left (forbid0 e100 h0 h49)
        have h54 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e5 h51 h2)
        have h58 : f 37 = 0 := (colors2 _).resolve_right (forbid0 e98 h52 h2)
        exact e8 ⟨h54.trans h58.symm, h58.trans h48.symm⟩
      ·
        have h60 : f 79 = 0 := (colors2 _).resolve_right (forbid2 e89 h35 h50)
        have h61 : f 57 = 0 := (colors2 _).resolve_right (forbid2 e117 h2 h50)
        have h62 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e9 h47 h60)
        have h64 : f 101 = 1 := (colors2 _).resolve_left (forbid2 e128 h61 h60)
        exact e13 ⟨h62.trans h2.symm, h2.trans h64.symm⟩

theorem chromatic102 : Exact support102 3 :=
  exact_succ (k := 2) upper102 lower102
theorem first_class_size102 : (support102.filter (fun x => coloring102 x = 0)).card = 23 := by decide

#print axioms chromatic102
#print axioms first_class_size102

def support103 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 16, 17, 19, 20, 22, 26, 27, 29, 30, 31, 37, 49, 50, 51, 53, 57, 58, 60, 62, 63, 65, 67, 78, 80, 81, 82, 87, 88, 90, 91, 92, 96, 98, 99, 101, 102, 103] : List ℕ).toFinset

def coloring103 (x : ℕ) : Fin 3 :=
  if (0xcc0d800008800a0020045a0264 : ℕ).testBit x then 0 else
  if (0x11006000214040000a000040a : ℕ).testBit x then 1 else 2

theorem upper103 : Colorable support103 3 :=
  Or.inr ⟨coloring103, by decide⟩

theorem lower103 : ¬ Colorable support103 2 := by
  apply noTwo_of_fixed 49 (by decide)
  intro f hf h0
  have e33 : ¬ (f 5 = f 27 ∧ f 27 = f 49) :=
    hf 5 (by decide) 27 (by decide) (by decide) (by decide)
  have e34 : ¬ (f 5 = f 29 ∧ f 29 = f 53) :=
    hf 5 (by decide) 29 (by decide) (by decide) (by decide)
  have e50 : ¬ (f 9 = f 29 ∧ f 29 = f 49) :=
    hf 9 (by decide) 29 (by decide) (by decide) (by decide)
  have e52 : ¬ (f 9 = f 31 ∧ f 31 = f 53) :=
    hf 9 (by decide) 31 (by decide) (by decide) (by decide)
  have e65 : ¬ (f 16 = f 53 ∧ f 53 = f 90) :=
    hf 16 (by decide) 53 (by decide) (by decide) (by decide)
  have e66 : ¬ (f 16 = f 57 ∧ f 57 = f 98) :=
    hf 16 (by decide) 57 (by decide) (by decide) (by decide)
  have e70 : ¬ (f 17 = f 49 ∧ f 49 = f 81) :=
    hf 17 (by decide) 49 (by decide) (by decide) (by decide)
  have e71 : ¬ (f 17 = f 58 ∧ f 58 = f 99) :=
    hf 17 (by decide) 58 (by decide) (by decide) (by decide)
  have e82 : ¬ (f 22 = f 51 ∧ f 51 = f 80) :=
    hf 22 (by decide) 51 (by decide) (by decide) (by decide)
  have e85 : ¬ (f 22 = f 62 ∧ f 62 = f 102) :=
    hf 22 (by decide) 62 (by decide) (by decide) (by decide)
  have e86 : ¬ (f 26 = f 53 ∧ f 53 = f 80) :=
    hf 26 (by decide) 53 (by decide) (by decide) (by decide)
  have e88 : ¬ (f 26 = f 58 ∧ f 58 = f 90) :=
    hf 26 (by decide) 58 (by decide) (by decide) (by decide)
  have e90 : ¬ (f 27 = f 29 ∧ f 29 = f 31) :=
    hf 27 (by decide) 29 (by decide) (by decide) (by decide)
  have e100 : ¬ (f 31 = f 49 ∧ f 49 = f 67) :=
    hf 31 (by decide) 49 (by decide) (by decide) (by decide)
  have e107 : ¬ (f 49 = f 51 ∧ f 51 = f 53) :=
    hf 49 (by decide) 51 (by decide) (by decide) (by decide)
  have e108 : ¬ (f 49 = f 53 ∧ f 53 = f 57) :=
    hf 49 (by decide) 53 (by decide) (by decide) (by decide)
  have e111 : ¬ (f 49 = f 65 ∧ f 65 = f 81) :=
    hf 49 (by decide) 65 (by decide) (by decide) (by decide)
  have e113 : ¬ (f 51 = f 57 ∧ f 57 = f 63) :=
    hf 51 (by decide) 57 (by decide) (by decide) (by decide)
  have e114 : ¬ (f 51 = f 58 ∧ f 58 = f 65) :=
    hf 51 (by decide) 58 (by decide) (by decide) (by decide)
  have e115 : ¬ (f 53 = f 58 ∧ f 58 = f 63) :=
    hf 53 (by decide) 58 (by decide) (by decide) (by decide)
  have e116 : ¬ (f 53 = f 60 ∧ f 60 = f 67) :=
    hf 53 (by decide) 60 (by decide) (by decide) (by decide)
  have e117 : ¬ (f 53 = f 67 ∧ f 67 = f 81) :=
    hf 53 (by decide) 67 (by decide) (by decide) (by decide)
  have e119 : ¬ (f 57 = f 60 ∧ f 60 = f 63) :=
    hf 57 (by decide) 60 (by decide) (by decide) (by decide)
  have e120 : ¬ (f 57 = f 62 ∧ f 62 = f 67) :=
    hf 57 (by decide) 62 (by decide) (by decide) (by decide)
  have e123 : ¬ (f 58 = f 60 ∧ f 60 = f 62) :=
    hf 58 (by decide) 60 (by decide) (by decide) (by decide)
  have e125 : ¬ (f 58 = f 80 ∧ f 80 = f 102) :=
    hf 58 (by decide) 80 (by decide) (by decide) (by decide)
  have e128 : ¬ (f 62 = f 80 ∧ f 80 = f 98) :=
    hf 62 (by decide) 80 (by decide) (by decide) (by decide)
  have e130 : ¬ (f 63 = f 65 ∧ f 65 = f 67) :=
    hf 63 (by decide) 65 (by decide) (by decide) (by decide)
  have e131 : ¬ (f 63 = f 81 ∧ f 81 = f 99) :=
    hf 63 (by decide) 81 (by decide) (by decide) (by decide)
  rcases colors2 (f 53) with h1 | h2
  ·
    have h3 : f 51 = 1 := (colors2 _).resolve_left (forbid1 e107 h0 h1)
    have h4 : f 57 = 1 := (colors2 _).resolve_left (forbid2 e108 h0 h1)
    have h5 : f 63 = 0 := (colors2 _).resolve_right (forbid2 e113 h3 h4)
    have h6 : f 58 = 1 := (colors2 _).resolve_left (forbid1 e115 h1 h5)
    have h7 : f 65 = 0 := (colors2 _).resolve_right (forbid2 e114 h3 h6)
    have h9 : f 67 = 1 := (colors2 _).resolve_left (forbid2 e130 h5 h7)
    have h10 : f 62 = 0 := (colors2 _).resolve_right (forbid1 e120 h4 h9)
    rcases colors2 (f 80) with h11 | h12
    ·
      have h13 : f 26 = 1 := (colors2 _).resolve_left (forbid0 e86 h1 h11)
      have h15 : f 98 = 1 := (colors2 _).resolve_left (forbid2 e128 h10 h11)
      have h19 : f 90 = 0 := (colors2 _).resolve_right (forbid2 e88 h13 h6)
      have h21 : f 16 = 0 := (colors2 _).resolve_right (forbid0 e66 h4 h15)
      exact e65 ⟨h21.trans h1.symm, h1.trans h19.symm⟩
    ·
      have h33 : f 22 = 0 := (colors2 _).resolve_right (forbid0 e82 h3 h12)
      have h35 : f 102 = 0 := (colors2 _).resolve_right (forbid2 e125 h6 h12)
      exact e85 ⟨h33.trans h10.symm, h10.trans h35.symm⟩
  ·
    rcases colors2 (f 67) with h37 | h38
    ·
      have h39 : f 31 = 1 := (colors2 _).resolve_left (forbid0 e100 h0 h37)
      have h41 : f 9 = 0 := (colors2 _).resolve_right (forbid0 e52 h39 h2)
      have h43 : f 29 = 1 := (colors2 _).resolve_left (forbid1 e50 h41 h0)
      have h45 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e34 h43 h2)
      have h46 : f 27 = 0 := (colors2 _).resolve_right (forbid0 e90 h43 h39)
      exact e33 ⟨h45.trans h46.symm, h46.trans h0.symm⟩
    ·
      have h54 : f 60 = 0 := (colors2 _).resolve_right (forbid1 e116 h2 h38)
      have h55 : f 81 = 0 := (colors2 _).resolve_right (forbid2 e117 h2 h38)
      have h57 : f 17 = 1 := (colors2 _).resolve_left (forbid0 e70 h0 h55)
      have h58 : f 65 = 1 := (colors2 _).resolve_left (forbid1 e111 h0 h55)
      have h59 : f 63 = 0 := (colors2 _).resolve_right (forbid0 e130 h58 h38)
      have h60 : f 57 = 1 := (colors2 _).resolve_left (forbid0 e119 h54 h59)
      have h61 : f 99 = 1 := (colors2 _).resolve_left (forbid2 e131 h59 h55)
      have h63 : f 62 = 0 := (colors2 _).resolve_right (forbid1 e120 h60 h38)
      have h65 : f 58 = 0 := (colors2 _).resolve_right (forbid1 e71 h57 h61)
      exact e123 ⟨h65.trans h54.symm, h54.trans h63.symm⟩

theorem chromatic103 : Exact support103 3 :=
  exact_succ (k := 2) upper103 lower103
theorem first_class_size103 : (support103.filter (fun x => coloring103 x = 0)).card = 22 := by decide

#print axioms chromatic103
#print axioms first_class_size103

def support104 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 12, 13, 14, 16, 17, 19, 23, 24, 25, 27, 28, 30, 43, 46, 50, 51, 52, 54, 55, 59, 60, 64, 66, 70, 71, 76, 79, 83, 84, 85, 89, 91, 92, 93, 96, 98, 99, 101, 103, 104] : List ℕ).toFinset

def coloring104 (x : ℕ) : Fin 3 :=
  if (0x91a1000c51880000002833064 : ℕ).testBit x then 0 else
  if (0x10420009000001448004808000a : ℕ).testBit x then 1 else 2

theorem upper104 : Colorable support104 3 :=
  Or.inr ⟨coloring104, by decide⟩

theorem lower104 : ¬ Colorable support104 2 := by
  apply noTwo_of_fixed 52 (by decide)
  intro f hf h0
  have e0 : ¬ (f 1 = f 2 ∧ f 2 = f 3) :=
    hf 1 (by decide) 2 (by decide) (by decide) (by decide)
  have e5 : ¬ (f 1 = f 28 ∧ f 28 = f 55) :=
    hf 1 (by decide) 28 (by decide) (by decide) (by decide)
  have e12 : ¬ (f 2 = f 5 ∧ f 5 = f 8) :=
    hf 2 (by decide) 5 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 2 = f 16 ∧ f 16 = f 30) :=
    hf 2 (by decide) 16 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 2 = f 24 ∧ f 24 = f 46) :=
    hf 2 (by decide) 24 (by decide) (by decide) (by decide)
  have e17 : ¬ (f 2 = f 27 ∧ f 27 = f 52) :=
    hf 2 (by decide) 27 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 2 = f 28 ∧ f 28 = f 54) :=
    hf 2 (by decide) 28 (by decide) (by decide) (by decide)
  have e20 : ¬ (f 2 = f 50 ∧ f 50 = f 98) :=
    hf 2 (by decide) 50 (by decide) (by decide) (by decide)
  have e29 : ¬ (f 3 = f 52 ∧ f 52 = f 101) :=
    hf 3 (by decide) 52 (by decide) (by decide) (by decide)
  have e32 : ¬ (f 5 = f 16 ∧ f 16 = f 27) :=
    hf 5 (by decide) 16 (by decide) (by decide) (by decide)
  have e33 : ¬ (f 5 = f 24 ∧ f 24 = f 43) :=
    hf 5 (by decide) 24 (by decide) (by decide) (by decide)
  have e35 : ¬ (f 5 = f 30 ∧ f 30 = f 55) :=
    hf 5 (by decide) 30 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 6 = f 28 ∧ f 28 = f 50) :=
    hf 6 (by decide) 28 (by decide) (by decide) (by decide)
  have e40 : ¬ (f 6 = f 30 ∧ f 30 = f 54) :=
    hf 6 (by decide) 30 (by decide) (by decide) (by decide)
  have e42 : ¬ (f 6 = f 52 ∧ f 52 = f 98) :=
    hf 6 (by decide) 52 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 6 = f 55 ∧ f 55 = f 104) :=
    hf 6 (by decide) 55 (by decide) (by decide) (by decide)
  have e44 : ¬ (f 8 = f 12 ∧ f 12 = f 16) :=
    hf 8 (by decide) 12 (by decide) (by decide) (by decide)
  have e45 : ¬ (f 8 = f 16 ∧ f 16 = f 24) :=
    hf 8 (by decide) 16 (by decide) (by decide) (by decide)
  have e48 : ¬ (f 8 = f 30 ∧ f 30 = f 52) :=
    hf 8 (by decide) 30 (by decide) (by decide) (by decide)
  have e49 : ¬ (f 8 = f 46 ∧ f 46 = f 84) :=
    hf 8 (by decide) 46 (by decide) (by decide) (by decide)
  have e50 : ¬ (f 8 = f 50 ∧ f 50 = f 92) :=
    hf 8 (by decide) 50 (by decide) (by decide) (by decide)
  have e54 : ¬ (f 12 = f 52 ∧ f 52 = f 92) :=
    hf 12 (by decide) 52 (by decide) (by decide) (by decide)
  have e55 : ¬ (f 12 = f 54 ∧ f 54 = f 96) :=
    hf 12 (by decide) 54 (by decide) (by decide) (by decide)
  have e68 : ¬ (f 16 = f 43 ∧ f 43 = f 70) :=
    hf 16 (by decide) 43 (by decide) (by decide) (by decide)
  have e69 : ¬ (f 16 = f 46 ∧ f 46 = f 76) :=
    hf 16 (by decide) 46 (by decide) (by decide) (by decide)
  have e70 : ¬ (f 16 = f 50 ∧ f 50 = f 84) :=
    hf 16 (by decide) 50 (by decide) (by decide) (by decide)
  have e71 : ¬ (f 16 = f 54 ∧ f 54 = f 92) :=
    hf 16 (by decide) 54 (by decide) (by decide) (by decide)
  have e91 : ¬ (f 24 = f 27 ∧ f 27 = f 30) :=
    hf 24 (by decide) 27 (by decide) (by decide) (by decide)
  have e92 : ¬ (f 24 = f 50 ∧ f 50 = f 76) :=
    hf 24 (by decide) 50 (by decide) (by decide) (by decide)
  have e93 : ¬ (f 24 = f 54 ∧ f 54 = f 84) :=
    hf 24 (by decide) 54 (by decide) (by decide) (by decide)
  have e94 : ¬ (f 24 = f 60 ∧ f 60 = f 96) :=
    hf 24 (by decide) 60 (by decide) (by decide) (by decide)
  have e106 : ¬ (f 28 = f 46 ∧ f 46 = f 64) :=
    hf 28 (by decide) 46 (by decide) (by decide) (by decide)
  have e107 : ¬ (f 28 = f 52 ∧ f 52 = f 76) :=
    hf 28 (by decide) 52 (by decide) (by decide) (by decide)
  have e110 : ¬ (f 30 = f 50 ∧ f 50 = f 70) :=
    hf 30 (by decide) 50 (by decide) (by decide) (by decide)
  have e116 : ¬ (f 46 = f 50 ∧ f 50 = f 54) :=
    hf 46 (by decide) 50 (by decide) (by decide) (by decide)
  have e119 : ¬ (f 50 = f 51 ∧ f 51 = f 52) :=
    hf 50 (by decide) 51 (by decide) (by decide) (by decide)
  have e120 : ¬ (f 50 = f 52 ∧ f 52 = f 54) :=
    hf 50 (by decide) 52 (by decide) (by decide) (by decide)
  have e121 : ¬ (f 50 = f 55 ∧ f 55 = f 60) :=
    hf 50 (by decide) 55 (by decide) (by decide) (by decide)
  have e127 : ¬ (f 51 = f 76 ∧ f 76 = f 101) :=
    hf 51 (by decide) 76 (by decide) (by decide) (by decide)
  have e129 : ¬ (f 52 = f 64 ∧ f 64 = f 76) :=
    hf 52 (by decide) 64 (by decide) (by decide) (by decide)
  have e132 : ¬ (f 54 = f 76 ∧ f 76 = f 98) :=
    hf 54 (by decide) 76 (by decide) (by decide) (by decide)
  have e139 : ¬ (f 60 = f 76 ∧ f 76 = f 92) :=
    hf 60 (by decide) 76 (by decide) (by decide) (by decide)
  have e142 : ¬ (f 64 = f 84 ∧ f 84 = f 104) :=
    hf 64 (by decide) 84 (by decide) (by decide) (by decide)
  have e149 : ¬ (f 76 = f 84 ∧ f 84 = f 92) :=
    hf 76 (by decide) 84 (by decide) (by decide) (by decide)
  have e169 : ¬ (f 98 = f 101 ∧ f 101 = f 104) :=
    hf 98 (by decide) 101 (by decide) (by decide) (by decide)
  rcases colors2 (f 50) with h1 | h2
  ·
    have h3 : f 51 = 1 := (colors2 _).resolve_left (forbid1 e119 h1 h0)
    have h4 : f 54 = 1 := (colors2 _).resolve_left (forbid2 e120 h1 h0)
    rcases colors2 (f 76) with h5 | h6
    ·
      have h7 : f 24 = 1 := (colors2 _).resolve_left (forbid0 e92 h1 h5)
      have h8 : f 28 = 1 := (colors2 _).resolve_left (forbid0 e107 h0 h5)
      have h9 : f 64 = 1 := (colors2 _).resolve_left (forbid1 e129 h0 h5)
      have h10 : f 84 = 0 := (colors2 _).resolve_right (forbid2 e93 h7 h4)
      have h14 : f 46 = 0 := (colors2 _).resolve_right (forbid1 e106 h8 h9)
      have h17 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e49 h14 h10)
      have h18 : f 16 = 1 := (colors2 _).resolve_left (forbid0 e70 h1 h10)
      exact e45 ⟨h17.trans h18.symm, h18.trans h7.symm⟩
    ·
      have h32 : f 101 = 0 := (colors2 _).resolve_right (forbid2 e127 h3 h6)
      have h33 : f 98 = 0 := (colors2 _).resolve_right (forbid2 e132 h4 h6)
      have h34 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e29 h0 h32)
      have h35 : f 104 = 1 := (colors2 _).resolve_left (forbid2 e169 h33 h32)
      have h36 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e20 h1 h33)
      have h37 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e42 h0 h33)
      have h38 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e0 h36 h34)
      have h41 : f 55 = 0 := (colors2 _).resolve_right (forbid1 e43 h37 h35)
      have h43 : f 28 = 0 := (colors2 _).resolve_right (forbid1 e18 h36 h4)
      exact e5 ⟨h38.trans h43.symm, h43.trans h41.symm⟩
  ·
    rcases colors2 (f 92) with h47 | h48
    ·
      have h49 : f 12 = 1 := (colors2 _).resolve_left (forbid0 e54 h0 h47)
      rcases colors2 (f 76) with h50 | h51
      ·
        have h52 : f 28 = 1 := (colors2 _).resolve_left (forbid0 e107 h0 h50)
        have h53 : f 64 = 1 := (colors2 _).resolve_left (forbid1 e129 h0 h50)
        have h54 : f 60 = 1 := (colors2 _).resolve_left (forbid0 e139 h50 h47)
        have h55 : f 84 = 1 := (colors2 _).resolve_left (forbid1 e149 h50 h47)
        have h56 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e39 h52 h2)
        have h58 : f 104 = 0 := (colors2 _).resolve_right (forbid2 e142 h53 h55)
        have h59 : f 55 = 0 := (colors2 _).resolve_right (forbid1 e121 h2 h54)
        exact e43 ⟨h56.trans h59.symm, h59.trans h58.symm⟩
      ·
        have h63 : f 24 = 0 := (colors2 _).resolve_right (forbid0 e92 h2 h51)
        rcases colors2 (f 16) with h64 | h65
        ·
          have h66 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e45 h64 h63)
          have h67 : f 54 = 1 := (colors2 _).resolve_left (forbid1 e71 h64 h47)
          have h68 : f 96 = 0 := (colors2 _).resolve_right (forbid2 e55 h49 h67)
          have h69 : f 46 = 0 := (colors2 _).resolve_right (forbid0 e116 h2 h67)
          have h70 : f 98 = 0 := (colors2 _).resolve_right (forbid2 e132 h67 h51)
          have h71 : f 60 = 1 := (colors2 _).resolve_left (forbid1 e94 h63 h68)
          have h73 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e16 h63 h69)
          have h74 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e42 h0 h70)
          have h76 : f 55 = 0 := (colors2 _).resolve_right (forbid1 e121 h2 h71)
          have h79 : f 5 = 0 := (colors2 _).resolve_right (forbid1 e12 h73 h66)
          have h82 : f 30 = 0 := (colors2 _).resolve_right (forbid1 e40 h74 h67)
          exact e35 ⟨h79.trans h82.symm, h82.trans h76.symm⟩
        ·
          have h85 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e44 h49 h65)
          have h87 : f 46 = 0 := (colors2 _).resolve_right (forbid1 e69 h65 h51)
          have h88 : f 84 = 0 := (colors2 _).resolve_right (forbid2 e70 h65 h2)
          exact e49 ⟨h85.trans h87.symm, h87.trans h88.symm⟩
    ·
      have h92 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e50 h2 h48)
      have h94 : f 30 = 1 := (colors2 _).resolve_left (forbid1 e48 h92 h0)
      have h96 : f 70 = 0 := (colors2 _).resolve_right (forbid2 e110 h94 h2)
      rcases colors2 (f 16) with h97 | h98
      ·
        have h100 : f 24 = 1 := (colors2 _).resolve_left (forbid2 e45 h92 h97)
        have h101 : f 43 = 1 := (colors2 _).resolve_left (forbid1 e68 h97 h96)
        have h103 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e33 h100 h101)
        have h104 : f 27 = 0 := (colors2 _).resolve_right (forbid1 e91 h100 h94)
        exact e32 ⟨h103.trans h97.symm, h97.trans h104.symm⟩
      ·
        have h113 : f 2 = 0 := (colors2 _).resolve_right (forbid0 e15 h98 h94)
        have h117 : f 5 = 1 := (colors2 _).resolve_left (forbid1 e12 h113 h92)
        have h119 : f 27 = 1 := (colors2 _).resolve_left (forbid1 e17 h113 h0)
        exact e32 ⟨h117.trans h98.symm, h98.trans h119.symm⟩

theorem chromatic104 : Exact support104 3 :=
  exact_succ (k := 2) upper104 lower104
theorem first_class_size104 : (support104.filter (fun x => coloring104 x = 0)).card = 22 := by decide

#print axioms chromatic104
#print axioms first_class_size104

def support105 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 12, 13, 14, 16, 17, 19, 23, 24, 25, 27, 28, 30, 45, 46, 47, 49, 50, 52, 56, 57, 58, 60, 61, 63, 78, 79, 80, 82, 83, 85, 89, 90, 91, 93, 94, 96, 100, 101, 102, 104, 105] : List ℕ).toFinset

def coloring105 (x : ℕ) : Fin 3 :=
  if (0x161402c40002602c000018a0168 : ℕ).testBit x then 0 else
  if (0x21002000000901400005a016000 : ℕ).testBit x then 1 else 2

theorem upper105 : Colorable support105 3 :=
  Or.inr ⟨coloring105, by decide⟩

theorem lower105 : ¬ Colorable support105 2 := by
  apply noTwo_of_fixed 52 (by decide)
  intro f hf h0
  have e12 : ¬ (f 2 = f 8 ∧ f 8 = f 14) :=
    hf 2 (by decide) 8 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 2 = f 24 ∧ f 24 = f 46) :=
    hf 2 (by decide) 24 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 2 = f 27 ∧ f 27 = f 52) :=
    hf 2 (by decide) 27 (by decide) (by decide) (by decide)
  have e17 : ¬ (f 2 = f 30 ∧ f 30 = f 58) :=
    hf 2 (by decide) 30 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 2 = f 46 ∧ f 46 = f 90) :=
    hf 2 (by decide) 46 (by decide) (by decide) (by decide)
  have e44 : ¬ (f 8 = f 27 ∧ f 27 = f 46) :=
    hf 8 (by decide) 27 (by decide) (by decide) (by decide)
  have e45 : ¬ (f 8 = f 30 ∧ f 30 = f 52) :=
    hf 8 (by decide) 30 (by decide) (by decide) (by decide)
  have e47 : ¬ (f 8 = f 49 ∧ f 49 = f 90) :=
    hf 8 (by decide) 49 (by decide) (by decide) (by decide)
  have e66 : ¬ (f 14 = f 30 ∧ f 30 = f 46) :=
    hf 14 (by decide) 30 (by decide) (by decide) (by decide)
  have e69 : ¬ (f 14 = f 52 ∧ f 52 = f 90) :=
    hf 14 (by decide) 52 (by decide) (by decide) (by decide)
  have e90 : ¬ (f 24 = f 27 ∧ f 27 = f 30) :=
    hf 24 (by decide) 27 (by decide) (by decide) (by decide)
  have e110 : ¬ (f 46 = f 49 ∧ f 49 = f 52) :=
    hf 46 (by decide) 49 (by decide) (by decide) (by decide)
  have e111 : ¬ (f 46 = f 52 ∧ f 52 = f 58) :=
    hf 46 (by decide) 52 (by decide) (by decide) (by decide)
  rcases colors2 (f 46) with h1 | h2
  ·
    have h3 : f 49 = 1 := (colors2 _).resolve_left (forbid1 e110 h1 h0)
    have h4 : f 58 = 1 := (colors2 _).resolve_left (forbid2 e111 h1 h0)
    rcases colors2 (f 2) with h5 | h6
    ·
      have h7 : f 24 = 1 := (colors2 _).resolve_left (forbid1 e15 h5 h1)
      have h8 : f 27 = 1 := (colors2 _).resolve_left (forbid1 e16 h5 h0)
      have h9 : f 90 = 1 := (colors2 _).resolve_left (forbid2 e18 h5 h1)
      have h11 : f 30 = 0 := (colors2 _).resolve_right (forbid2 e90 h7 h8)
      have h16 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e47 h3 h9)
      exact e45 ⟨h16.trans h11.symm, h11.trans h0.symm⟩
    ·
      have h24 : f 30 = 0 := (colors2 _).resolve_right (forbid1 e17 h6 h4)
      have h26 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e45 h24 h0)
      have h27 : f 14 = 1 := (colors2 _).resolve_left (forbid0 e66 h24 h1)
      exact e12 ⟨h6.trans h26.symm, h26.trans h27.symm⟩
  ·
    rcases colors2 (f 2) with h30 | h31
    ·
      have h32 : f 27 = 1 := (colors2 _).resolve_left (forbid1 e16 h30 h0)
      have h34 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e44 h32 h2)
      have h36 : f 14 = 1 := (colors2 _).resolve_left (forbid2 e12 h30 h34)
      have h37 : f 30 = 1 := (colors2 _).resolve_left (forbid1 e45 h34 h0)
      exact e66 ⟨h36.trans h37.symm, h37.trans h2.symm⟩
    ·
      have h44 : f 90 = 0 := (colors2 _).resolve_right (forbid2 e18 h31 h2)
      have h47 : f 14 = 1 := (colors2 _).resolve_left (forbid0 e69 h0 h44)
      have h52 : f 8 = 0 := (colors2 _).resolve_right (forbid1 e12 h31 h47)
      have h53 : f 30 = 0 := (colors2 _).resolve_right (forbid1 e66 h47 h2)
      exact e45 ⟨h52.trans h53.symm, h53.trans h0.symm⟩

theorem chromatic105 : Exact support105 3 :=
  exact_succ (k := 2) upper105 lower105
theorem first_class_size105 : (support105.filter (fun x => coloring105 x = 0)).card = 23 := by decide

#print axioms chromatic105
#print axioms first_class_size105

def support106 : Finset ℕ := ([1, 2, 4, 5, 7, 11, 12, 13, 15, 16, 18, 22, 23, 24, 26, 27, 29, 33, 45, 46, 48, 49, 51, 55, 56, 57, 59, 60, 62, 66, 78, 79, 81, 82, 84, 88, 89, 90, 92, 93, 95, 99, 100, 101, 103, 104, 106] : List ℕ).toFinset

def coloring106 (x : ℕ) : Fin 3 :=
  if (0x430a006c0041001600220c100b4 : ℕ).testBit x then 0 else
  if (0x18011000000428a00000900b002 : ℕ).testBit x then 1 else 2

theorem upper106 : Colorable support106 3 :=
  Or.inr ⟨coloring106, by decide⟩

theorem lower106 : ¬ Colorable support106 2 := by
  apply noTwo_of_fixed 51 (by decide)
  intro f hf h0
  have e0 : ¬ (f 1 = f 4 ∧ f 4 = f 7) :=
    hf 1 (by decide) 4 (by decide) (by decide) (by decide)
  have e1 : ¬ (f 1 = f 7 ∧ f 7 = f 13) :=
    hf 1 (by decide) 7 (by decide) (by decide) (by decide)
  have e3 : ¬ (f 1 = f 15 ∧ f 15 = f 29) :=
    hf 1 (by decide) 15 (by decide) (by decide) (by decide)
  have e5 : ¬ (f 1 = f 26 ∧ f 26 = f 51) :=
    hf 1 (by decide) 26 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 1 = f 45 ∧ f 45 = f 89) :=
    hf 1 (by decide) 45 (by decide) (by decide) (by decide)
  have e8 : ¬ (f 1 = f 48 ∧ f 48 = f 95) :=
    hf 1 (by decide) 48 (by decide) (by decide) (by decide)
  have e20 : ¬ (f 4 = f 15 ∧ f 15 = f 26) :=
    hf 4 (by decide) 15 (by decide) (by decide) (by decide)
  have e29 : ¬ (f 7 = f 11 ∧ f 11 = f 15) :=
    hf 7 (by decide) 11 (by decide) (by decide) (by decide)
  have e30 : ¬ (f 7 = f 15 ∧ f 15 = f 23) :=
    hf 7 (by decide) 15 (by decide) (by decide) (by decide)
  have e32 : ¬ (f 7 = f 26 ∧ f 26 = f 45) :=
    hf 7 (by decide) 26 (by decide) (by decide) (by decide)
  have e33 : ¬ (f 7 = f 29 ∧ f 29 = f 51) :=
    hf 7 (by decide) 29 (by decide) (by decide) (by decide)
  have e35 : ¬ (f 7 = f 48 ∧ f 48 = f 89) :=
    hf 7 (by decide) 48 (by decide) (by decide) (by decide)
  have e36 : ¬ (f 7 = f 51 ∧ f 51 = f 95) :=
    hf 7 (by decide) 51 (by decide) (by decide) (by decide)
  have e41 : ¬ (f 11 = f 33 ∧ f 33 = f 55) :=
    hf 11 (by decide) 33 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 13 = f 51 ∧ f 51 = f 89) :=
    hf 13 (by decide) 51 (by decide) (by decide) (by decide)
  have e64 : ¬ (f 15 = f 33 ∧ f 33 = f 51) :=
    hf 15 (by decide) 33 (by decide) (by decide) (by decide)
  have e83 : ¬ (f 23 = f 26 ∧ f 26 = f 29) :=
    hf 23 (by decide) 26 (by decide) (by decide) (by decide)
  have e101 : ¬ (f 29 = f 62 ∧ f 62 = f 95) :=
    hf 29 (by decide) 62 (by decide) (by decide) (by decide)
  have e108 : ¬ (f 45 = f 48 ∧ f 48 = f 51) :=
    hf 45 (by decide) 48 (by decide) (by decide) (by decide)
  have e114 : ¬ (f 48 = f 55 ∧ f 55 = f 62) :=
    hf 48 (by decide) 55 (by decide) (by decide) (by decide)
  rcases colors2 (f 7) with h1 | h2
  ·
    have h3 : f 29 = 1 := (colors2 _).resolve_left (forbid1 e33 h1 h0)
    have h4 : f 95 = 1 := (colors2 _).resolve_left (forbid2 e36 h1 h0)
    have h5 : f 62 = 0 := (colors2 _).resolve_right (forbid1 e101 h3 h4)
    rcases colors2 (f 1) with h6 | h7
    ·
      have h8 : f 4 = 1 := (colors2 _).resolve_left (forbid1 e0 h6 h1)
      have h10 : f 26 = 1 := (colors2 _).resolve_left (forbid1 e5 h6 h0)
      have h13 : f 15 = 0 := (colors2 _).resolve_right (forbid1 e20 h8 h10)
      have h17 : f 23 = 0 := (colors2 _).resolve_right (forbid0 e83 h10 h3)
      exact e30 ⟨h1.trans h13.symm, h13.trans h17.symm⟩
    ·
      have h22 : f 15 = 0 := (colors2 _).resolve_right (forbid1 e3 h7 h3)
      have h24 : f 48 = 0 := (colors2 _).resolve_right (forbid1 e8 h7 h4)
      have h25 : f 11 = 1 := (colors2 _).resolve_left (forbid1 e29 h1 h22)
      have h27 : f 33 = 1 := (colors2 _).resolve_left (forbid1 e64 h22 h0)
      have h33 : f 55 = 1 := (colors2 _).resolve_left (forbid1 e114 h24 h5)
      exact e41 ⟨h25.trans h27.symm, h27.trans h33.symm⟩
  ·
    rcases colors2 (f 1) with h35 | h36
    ·
      have h37 : f 26 = 1 := (colors2 _).resolve_left (forbid1 e5 h35 h0)
      have h39 : f 45 = 0 := (colors2 _).resolve_right (forbid2 e32 h2 h37)
      have h41 : f 89 = 1 := (colors2 _).resolve_left (forbid2 e7 h35 h39)
      have h42 : f 48 = 1 := (colors2 _).resolve_left (forbid1 e108 h39 h0)
      exact e35 ⟨h2.trans h42.symm, h42.trans h41.symm⟩
    ·
      have h49 : f 13 = 0 := (colors2 _).resolve_right (forbid2 e1 h36 h2)
      have h51 : f 89 = 1 := (colors2 _).resolve_left (forbid2 e59 h49 h0)
      have h52 : f 45 = 0 := (colors2 _).resolve_right (forbid1 e7 h36 h51)
      have h53 : f 48 = 0 := (colors2 _).resolve_right (forbid1 e35 h2 h51)
      exact e108 ⟨h52.trans h53.symm, h53.trans h0.symm⟩

theorem chromatic106 : Exact support106 3 :=
  exact_succ (k := 2) upper106 lower106
theorem first_class_size106 : (support106.filter (fun x => coloring106 x = 0)).card = 23 := by decide

#print axioms chromatic106
#print axioms first_class_size106

def support107 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 12, 13, 14, 16, 17, 19, 23, 24, 25, 27, 28, 30, 45, 46, 47, 49, 50, 52, 56, 57, 58, 60, 61, 63, 78, 79, 80, 82, 83, 85, 89, 90, 91, 93, 94, 96, 100, 101, 102, 104, 105, 107] : List ℕ).toFinset

def coloring107 (x : ℕ) : Fin 3 :=
  if (0x16142294000a2022000008b4148 : ℕ).testBit x then 0 else
  if (0x2002c0480000504000018003026 : ℕ).testBit x then 1 else 2

theorem upper107 : Colorable support107 3 :=
  Or.inr ⟨coloring107, by decide⟩

theorem lower107 : ¬ Colorable support107 2 := by
  apply noTwo_of_fixed 52 (by decide)
  intro f hf h0
  have e12 : ¬ (f 2 = f 8 ∧ f 8 = f 14) :=
    hf 2 (by decide) 8 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 2 = f 24 ∧ f 24 = f 46) :=
    hf 2 (by decide) 24 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 2 = f 27 ∧ f 27 = f 52) :=
    hf 2 (by decide) 27 (by decide) (by decide) (by decide)
  have e17 : ¬ (f 2 = f 30 ∧ f 30 = f 58) :=
    hf 2 (by decide) 30 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 2 = f 46 ∧ f 46 = f 90) :=
    hf 2 (by decide) 46 (by decide) (by decide) (by decide)
  have e45 : ¬ (f 8 = f 27 ∧ f 27 = f 46) :=
    hf 8 (by decide) 27 (by decide) (by decide) (by decide)
  have e46 : ¬ (f 8 = f 30 ∧ f 30 = f 52) :=
    hf 8 (by decide) 30 (by decide) (by decide) (by decide)
  have e48 : ¬ (f 8 = f 49 ∧ f 49 = f 90) :=
    hf 8 (by decide) 49 (by decide) (by decide) (by decide)
  have e68 : ¬ (f 14 = f 30 ∧ f 30 = f 46) :=
    hf 14 (by decide) 30 (by decide) (by decide) (by decide)
  have e71 : ¬ (f 14 = f 52 ∧ f 52 = f 90) :=
    hf 14 (by decide) 52 (by decide) (by decide) (by decide)
  have e93 : ¬ (f 24 = f 27 ∧ f 27 = f 30) :=
    hf 24 (by decide) 27 (by decide) (by decide) (by decide)
  have e113 : ¬ (f 46 = f 49 ∧ f 49 = f 52) :=
    hf 46 (by decide) 49 (by decide) (by decide) (by decide)
  have e114 : ¬ (f 46 = f 52 ∧ f 52 = f 58) :=
    hf 46 (by decide) 52 (by decide) (by decide) (by decide)
  rcases colors2 (f 46) with h1 | h2
  ·
    have h3 : f 49 = 1 := (colors2 _).resolve_left (forbid1 e113 h1 h0)
    have h4 : f 58 = 1 := (colors2 _).resolve_left (forbid2 e114 h1 h0)
    rcases colors2 (f 2) with h5 | h6
    ·
      have h7 : f 24 = 1 := (colors2 _).resolve_left (forbid1 e15 h5 h1)
      have h8 : f 27 = 1 := (colors2 _).resolve_left (forbid1 e16 h5 h0)
      have h9 : f 90 = 1 := (colors2 _).resolve_left (forbid2 e18 h5 h1)
      have h11 : f 30 = 0 := (colors2 _).resolve_right (forbid2 e93 h7 h8)
      have h16 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e48 h3 h9)
      exact e46 ⟨h16.trans h11.symm, h11.trans h0.symm⟩
    ·
      have h24 : f 30 = 0 := (colors2 _).resolve_right (forbid1 e17 h6 h4)
      have h26 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e46 h24 h0)
      have h27 : f 14 = 1 := (colors2 _).resolve_left (forbid0 e68 h24 h1)
      exact e12 ⟨h6.trans h26.symm, h26.trans h27.symm⟩
  ·
    rcases colors2 (f 2) with h30 | h31
    ·
      have h32 : f 27 = 1 := (colors2 _).resolve_left (forbid1 e16 h30 h0)
      have h34 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e45 h32 h2)
      have h36 : f 14 = 1 := (colors2 _).resolve_left (forbid2 e12 h30 h34)
      have h37 : f 30 = 1 := (colors2 _).resolve_left (forbid1 e46 h34 h0)
      exact e68 ⟨h36.trans h37.symm, h37.trans h2.symm⟩
    ·
      have h44 : f 90 = 0 := (colors2 _).resolve_right (forbid2 e18 h31 h2)
      have h47 : f 14 = 1 := (colors2 _).resolve_left (forbid0 e71 h0 h44)
      have h52 : f 8 = 0 := (colors2 _).resolve_right (forbid1 e12 h31 h47)
      have h53 : f 30 = 0 := (colors2 _).resolve_right (forbid1 e68 h47 h2)
      exact e46 ⟨h52.trans h53.symm, h53.trans h0.symm⟩

theorem chromatic107 : Exact support107 3 :=
  exact_succ (k := 2) upper107 lower107
theorem first_class_size107 : (support107.filter (fun x => coloring107 x = 0)).card = 23 := by decide

#print axioms chromatic107
#print axioms first_class_size107

def support108 : Finset ℕ := ([2, 3, 4, 6, 7, 9, 13, 14, 15, 17, 18, 20, 24, 25, 26, 28, 29, 31, 46, 47, 48, 50, 51, 53, 57, 58, 59, 61, 62, 64, 79, 80, 81, 83, 84, 86, 90, 91, 92, 94, 95, 97, 101, 102, 103, 105, 106, 108] : List ℕ).toFinset

def coloring108 (x : ℕ) : Fin 3 :=
  if (0x2c2845280014404400001168290 : ℕ).testBit x then 0 else
  if (0x400580900000a0800003000604c : ℕ).testBit x then 1 else 2

theorem upper108 : Colorable support108 3 :=
  Or.inr ⟨coloring108, by decide⟩

theorem lower108 : ¬ Colorable support108 2 := by
  apply noTwo_of_fixed 53 (by decide)
  intro f hf h0
  have e12 : ¬ (f 3 = f 9 ∧ f 9 = f 15) :=
    hf 3 (by decide) 9 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 3 = f 25 ∧ f 25 = f 47) :=
    hf 3 (by decide) 25 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 3 = f 28 ∧ f 28 = f 53) :=
    hf 3 (by decide) 28 (by decide) (by decide) (by decide)
  have e17 : ¬ (f 3 = f 31 ∧ f 31 = f 59) :=
    hf 3 (by decide) 31 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 3 = f 47 ∧ f 47 = f 91) :=
    hf 3 (by decide) 47 (by decide) (by decide) (by decide)
  have e45 : ¬ (f 9 = f 28 ∧ f 28 = f 47) :=
    hf 9 (by decide) 28 (by decide) (by decide) (by decide)
  have e46 : ¬ (f 9 = f 31 ∧ f 31 = f 53) :=
    hf 9 (by decide) 31 (by decide) (by decide) (by decide)
  have e48 : ¬ (f 9 = f 50 ∧ f 50 = f 91) :=
    hf 9 (by decide) 50 (by decide) (by decide) (by decide)
  have e68 : ¬ (f 15 = f 31 ∧ f 31 = f 47) :=
    hf 15 (by decide) 31 (by decide) (by decide) (by decide)
  have e71 : ¬ (f 15 = f 53 ∧ f 53 = f 91) :=
    hf 15 (by decide) 53 (by decide) (by decide) (by decide)
  have e93 : ¬ (f 25 = f 28 ∧ f 28 = f 31) :=
    hf 25 (by decide) 28 (by decide) (by decide) (by decide)
  have e113 : ¬ (f 47 = f 50 ∧ f 50 = f 53) :=
    hf 47 (by decide) 50 (by decide) (by decide) (by decide)
  have e114 : ¬ (f 47 = f 53 ∧ f 53 = f 59) :=
    hf 47 (by decide) 53 (by decide) (by decide) (by decide)
  rcases colors2 (f 47) with h1 | h2
  ·
    have h3 : f 50 = 1 := (colors2 _).resolve_left (forbid1 e113 h1 h0)
    have h4 : f 59 = 1 := (colors2 _).resolve_left (forbid2 e114 h1 h0)
    rcases colors2 (f 3) with h5 | h6
    ·
      have h7 : f 25 = 1 := (colors2 _).resolve_left (forbid1 e15 h5 h1)
      have h8 : f 28 = 1 := (colors2 _).resolve_left (forbid1 e16 h5 h0)
      have h9 : f 91 = 1 := (colors2 _).resolve_left (forbid2 e18 h5 h1)
      have h11 : f 31 = 0 := (colors2 _).resolve_right (forbid2 e93 h7 h8)
      have h16 : f 9 = 0 := (colors2 _).resolve_right (forbid0 e48 h3 h9)
      exact e46 ⟨h16.trans h11.symm, h11.trans h0.symm⟩
    ·
      have h24 : f 31 = 0 := (colors2 _).resolve_right (forbid1 e17 h6 h4)
      have h26 : f 9 = 1 := (colors2 _).resolve_left (forbid0 e46 h24 h0)
      have h27 : f 15 = 1 := (colors2 _).resolve_left (forbid0 e68 h24 h1)
      exact e12 ⟨h6.trans h26.symm, h26.trans h27.symm⟩
  ·
    rcases colors2 (f 3) with h30 | h31
    ·
      have h32 : f 28 = 1 := (colors2 _).resolve_left (forbid1 e16 h30 h0)
      have h34 : f 9 = 0 := (colors2 _).resolve_right (forbid0 e45 h32 h2)
      have h36 : f 15 = 1 := (colors2 _).resolve_left (forbid2 e12 h30 h34)
      have h37 : f 31 = 1 := (colors2 _).resolve_left (forbid1 e46 h34 h0)
      exact e68 ⟨h36.trans h37.symm, h37.trans h2.symm⟩
    ·
      have h44 : f 91 = 0 := (colors2 _).resolve_right (forbid2 e18 h31 h2)
      have h47 : f 15 = 1 := (colors2 _).resolve_left (forbid0 e71 h0 h44)
      have h52 : f 9 = 0 := (colors2 _).resolve_right (forbid1 e12 h31 h47)
      have h53 : f 31 = 0 := (colors2 _).resolve_right (forbid1 e68 h47 h2)
      exact e46 ⟨h52.trans h53.symm, h53.trans h0.symm⟩

theorem chromatic108 : Exact support108 3 :=
  exact_succ (k := 2) upper108 lower108
theorem first_class_size108 : (support108.filter (fun x => coloring108 x = 0)).card = 23 := by decide

#print axioms chromatic108
#print axioms first_class_size108

def support109 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 14, 16, 18, 19, 21, 25, 26, 28, 29, 30, 43, 45, 47, 48, 50, 51, 52, 56, 58, 59, 61, 62, 63, 80, 81, 82, 84, 85, 87, 91, 92, 93, 95, 96, 98, 102, 103, 104, 106, 107, 109] : List ℕ).toFinset

def coloring109 (x : ℕ) : Fin 3 :=
  if (0xd858805000000182800642c002c : ℕ).testBit x then 0 else
  if (0x2040208000002904800010004100 : ℕ).testBit x then 1 else 2

theorem upper109 : Colorable support109 3 :=
  Or.inr ⟨coloring109, by decide⟩

theorem lower109 : ¬ Colorable support109 2 := by
  apply noTwo_of_fixed 56 (by decide)
  intro f hf h0
  have e2 : ¬ (f 1 = f 5 ∧ f 5 = f 9) :=
    hf 1 (by decide) 5 (by decide) (by decide) (by decide)
  have e3 : ¬ (f 1 = f 26 ∧ f 26 = f 51) :=
    hf 1 (by decide) 26 (by decide) (by decide) (by decide)
  have e4 : ¬ (f 1 = f 30 ∧ f 30 = f 59) :=
    hf 1 (by decide) 30 (by decide) (by decide) (by decide)
  have e22 : ¬ (f 3 = f 6 ∧ f 6 = f 9) :=
    hf 3 (by decide) 6 (by decide) (by decide) (by decide)
  have e26 : ¬ (f 3 = f 45 ∧ f 45 = f 87) :=
    hf 3 (by decide) 45 (by decide) (by decide) (by decide)
  have e29 : ¬ (f 3 = f 56 ∧ f 56 = f 109) :=
    hf 3 (by decide) 56 (by decide) (by decide) (by decide)
  have e31 : ¬ (f 5 = f 26 ∧ f 26 = f 47) :=
    hf 5 (by decide) 26 (by decide) (by decide) (by decide)
  have e32 : ¬ (f 5 = f 28 ∧ f 28 = f 51) :=
    hf 5 (by decide) 28 (by decide) (by decide) (by decide)
  have e44 : ¬ (f 6 = f 51 ∧ f 51 = f 96) :=
    hf 6 (by decide) 51 (by decide) (by decide) (by decide)
  have e58 : ¬ (f 9 = f 26 ∧ f 26 = f 43) :=
    hf 9 (by decide) 26 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 9 = f 28 ∧ f 28 = f 47) :=
    hf 9 (by decide) 28 (by decide) (by decide) (by decide)
  have e60 : ¬ (f 9 = f 30 ∧ f 30 = f 51) :=
    hf 9 (by decide) 30 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 9 = f 45 ∧ f 45 = f 81) :=
    hf 9 (by decide) 45 (by decide) (by decide) (by decide)
  have e67 : ¬ (f 9 = f 56 ∧ f 56 = f 103) :=
    hf 9 (by decide) 56 (by decide) (by decide) (by decide)
  have e69 : ¬ (f 9 = f 59 ∧ f 59 = f 109) :=
    hf 9 (by decide) 59 (by decide) (by decide) (by decide)
  have e102 : ¬ (f 26 = f 28 ∧ f 28 = f 30) :=
    hf 26 (by decide) 28 (by decide) (by decide) (by decide)
  have e103 : ¬ (f 26 = f 59 ∧ f 59 = f 92) :=
    hf 26 (by decide) 59 (by decide) (by decide) (by decide)
  have e104 : ¬ (f 26 = f 61 ∧ f 61 = f 96) :=
    hf 26 (by decide) 61 (by decide) (by decide) (by decide)
  have e105 : ¬ (f 26 = f 62 ∧ f 62 = f 98) :=
    hf 26 (by decide) 62 (by decide) (by decide) (by decide)
  have e116 : ¬ (f 30 = f 43 ∧ f 43 = f 56) :=
    hf 30 (by decide) 43 (by decide) (by decide) (by decide)
  have e118 : ¬ (f 30 = f 61 ∧ f 61 = f 92) :=
    hf 30 (by decide) 61 (by decide) (by decide) (by decide)
  have e122 : ¬ (f 43 = f 51 ∧ f 51 = f 59) :=
    hf 43 (by decide) 51 (by decide) (by decide) (by decide)
  have e132 : ¬ (f 51 = f 56 ∧ f 56 = f 61) :=
    hf 51 (by decide) 56 (by decide) (by decide) (by decide)
  have e134 : ¬ (f 56 = f 59 ∧ f 59 = f 62) :=
    hf 56 (by decide) 59 (by decide) (by decide) (by decide)
  have e136 : ¬ (f 56 = f 81 ∧ f 81 = f 106) :=
    hf 56 (by decide) 81 (by decide) (by decide) (by decide)
  have e141 : ¬ (f 59 = f 81 ∧ f 81 = f 103) :=
    hf 59 (by decide) 81 (by decide) (by decide) (by decide)
  have e156 : ¬ (f 81 = f 84 ∧ f 84 = f 87) :=
    hf 81 (by decide) 84 (by decide) (by decide) (by decide)
  have e158 : ¬ (f 81 = f 92 ∧ f 92 = f 103) :=
    hf 81 (by decide) 92 (by decide) (by decide) (by decide)
  have e159 : ¬ (f 81 = f 95 ∧ f 95 = f 109) :=
    hf 81 (by decide) 95 (by decide) (by decide) (by decide)
  have e165 : ¬ (f 84 = f 95 ∧ f 95 = f 106) :=
    hf 84 (by decide) 95 (by decide) (by decide) (by decide)
  have e172 : ¬ (f 92 = f 95 ∧ f 95 = f 98) :=
    hf 92 (by decide) 95 (by decide) (by decide) (by decide)
  have e179 : ¬ (f 103 = f 106 ∧ f 106 = f 109) :=
    hf 103 (by decide) 106 (by decide) (by decide) (by decide)
  rcases colors2 (f 9) with h1 | h2
  ·
    have h3 : f 103 = 1 := (colors2 _).resolve_left (forbid2 e67 h1 h0)
    rcases colors2 (f 81) with h4 | h5
    ·
      have h6 : f 45 = 1 := (colors2 _).resolve_left (forbid1 e61 h1 h4)
      have h7 : f 106 = 1 := (colors2 _).resolve_left (forbid2 e136 h0 h4)
      have h8 : f 109 = 0 := (colors2 _).resolve_right (forbid2 e179 h3 h7)
      have h9 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e29 h0 h8)
      have h11 : f 95 = 1 := (colors2 _).resolve_left (forbid1 e159 h4 h8)
      have h12 : f 87 = 0 := (colors2 _).resolve_right (forbid2 e26 h9 h6)
      have h14 : f 84 = 0 := (colors2 _).resolve_right (forbid0 e165 h11 h7)
      exact e156 ⟨h4.trans h14.symm, h14.trans h12.symm⟩
    ·
      have h17 : f 59 = 0 := (colors2 _).resolve_right (forbid0 e141 h5 h3)
      have h18 : f 92 = 0 := (colors2 _).resolve_right (forbid1 e158 h5 h3)
      have h19 : f 109 = 1 := (colors2 _).resolve_left (forbid2 e69 h1 h17)
      have h20 : f 26 = 1 := (colors2 _).resolve_left (forbid0 e103 h17 h18)
      have h21 : f 62 = 1 := (colors2 _).resolve_left (forbid2 e134 h0 h17)
      have h22 : f 95 = 0 := (colors2 _).resolve_right (forbid1 e159 h5 h19)
      have h24 : f 98 = 0 := (colors2 _).resolve_right (forbid2 e105 h20 h21)
      exact e172 ⟨h18.trans h22.symm, h22.trans h24.symm⟩
  ·
    rcases colors2 (f 30) with h30 | h31
    ·
      have h32 : f 43 = 1 := (colors2 _).resolve_left (forbid1 e116 h30 h0)
      have h34 : f 26 = 0 := (colors2 _).resolve_right (forbid1 e58 h2 h32)
      have h35 : f 28 = 1 := (colors2 _).resolve_left (forbid1 e102 h34 h30)
      have h36 : f 47 = 0 := (colors2 _).resolve_right (forbid2 e59 h2 h35)
      have h38 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e31 h34 h36)
      have h40 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e2 h38 h2)
      have h42 : f 51 = 0 := (colors2 _).resolve_right (forbid2 e32 h38 h35)
      exact e3 ⟨h40.trans h34.symm, h34.trans h42.symm⟩
    ·
      have h46 : f 51 = 0 := (colors2 _).resolve_right (forbid2 e60 h2 h31)
      have h47 : f 61 = 1 := (colors2 _).resolve_left (forbid2 e132 h46 h0)
      have h48 : f 92 = 0 := (colors2 _).resolve_right (forbid2 e118 h31 h47)
      rcases colors2 (f 59) with h49 | h50
      ·
        have h51 : f 26 = 1 := (colors2 _).resolve_left (forbid0 e103 h49 h48)
        have h52 : f 43 = 1 := (colors2 _).resolve_left (forbid0 e122 h46 h49)
        exact e58 ⟨h2.trans h51.symm, h51.trans h52.symm⟩
      ·
        have h54 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e4 h31 h50)
        have h55 : f 109 = 0 := (colors2 _).resolve_right (forbid2 e69 h2 h50)
        have h57 : f 26 = 1 := (colors2 _).resolve_left (forbid1 e3 h54 h46)
        have h58 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e29 h0 h55)
        have h62 : f 96 = 0 := (colors2 _).resolve_right (forbid2 e104 h57 h47)
        have h63 : f 6 = 0 := (colors2 _).resolve_right (forbid1 e22 h58 h2)
        exact e44 ⟨h63.trans h46.symm, h46.trans h62.symm⟩

theorem chromatic109 : Exact support109 3 :=
  exact_succ (k := 2) upper109 lower109
theorem first_class_size109 : (support109.filter (fun x => coloring109 x = 0)).card = 23 := by decide

#print axioms chromatic109
#print axioms first_class_size109

def support110 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 14, 16, 18, 19, 21, 25, 26, 28, 29, 30, 43, 45, 47, 48, 50, 51, 52, 56, 58, 59, 61, 62, 63, 80, 81, 82, 84, 85, 87, 91, 92, 93, 95, 96, 102, 103, 104, 106, 107, 109, 110] : List ℕ).toFinset

def coloring110 (x : ℕ) : Fin 3 :=
  if (0x218108a500008c01a000142c0046 : ℕ).testBit x then 0 else
  if (0xc40800200002004080060004208 : ℕ).testBit x then 1 else 2

theorem upper110 : Colorable support110 3 :=
  Or.inr ⟨coloring110, by decide⟩

theorem lower110 : ¬ Colorable support110 2 := by
  apply noTwo_of_fixed 56 (by decide)
  intro f hf h0
  have e10 : ¬ (f 2 = f 8 ∧ f 8 = f 14) :=
    hf 2 (by decide) 8 (by decide) (by decide) (by decide)
  have e13 : ¬ (f 2 = f 16 ∧ f 16 = f 30) :=
    hf 2 (by decide) 16 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 2 = f 29 ∧ f 29 = f 56) :=
    hf 2 (by decide) 29 (by decide) (by decide) (by decide)
  have e17 : ¬ (f 2 = f 30 ∧ f 30 = f 58) :=
    hf 2 (by decide) 30 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 2 = f 43 ∧ f 43 = f 84) :=
    hf 2 (by decide) 43 (by decide) (by decide) (by decide)
  have e21 : ¬ (f 2 = f 56 ∧ f 56 = f 110) :=
    hf 2 (by decide) 56 (by decide) (by decide) (by decide)
  have e48 : ¬ (f 8 = f 19 ∧ f 19 = f 30) :=
    hf 8 (by decide) 19 (by decide) (by decide) (by decide)
  have e50 : ¬ (f 8 = f 29 ∧ f 29 = f 50) :=
    hf 8 (by decide) 29 (by decide) (by decide) (by decide)
  have e55 : ¬ (f 8 = f 56 ∧ f 56 = f 104) :=
    hf 8 (by decide) 56 (by decide) (by decide) (by decide)
  have e76 : ¬ (f 14 = f 59 ∧ f 59 = f 104) :=
    hf 14 (by decide) 59 (by decide) (by decide) (by decide)
  have e77 : ¬ (f 14 = f 62 ∧ f 62 = f 110) :=
    hf 14 (by decide) 62 (by decide) (by decide) (by decide)
  have e81 : ¬ (f 16 = f 56 ∧ f 56 = f 96) :=
    hf 16 (by decide) 56 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 16 = f 63 ∧ f 63 = f 110) :=
    hf 16 (by decide) 63 (by decide) (by decide) (by decide)
  have e89 : ¬ (f 19 = f 50 ∧ f 50 = f 81) :=
    hf 19 (by decide) 50 (by decide) (by decide) (by decide)
  have e106 : ¬ (f 28 = f 29 ∧ f 29 = f 30) :=
    hf 28 (by decide) 29 (by decide) (by decide) (by decide)
  have e107 : ¬ (f 28 = f 43 ∧ f 43 = f 58) :=
    hf 28 (by decide) 43 (by decide) (by decide) (by decide)
  have e109 : ¬ (f 28 = f 56 ∧ f 56 = f 84) :=
    hf 28 (by decide) 56 (by decide) (by decide) (by decide)
  have e115 : ¬ (f 30 = f 43 ∧ f 43 = f 56) :=
    hf 30 (by decide) 43 (by decide) (by decide) (by decide)
  have e116 : ¬ (f 30 = f 56 ∧ f 56 = f 82) :=
    hf 30 (by decide) 56 (by decide) (by decide) (by decide)
  have e117 : ¬ (f 30 = f 61 ∧ f 61 = f 92) :=
    hf 30 (by decide) 61 (by decide) (by decide) (by decide)
  have e118 : ¬ (f 30 = f 63 ∧ f 63 = f 96) :=
    hf 30 (by decide) 63 (by decide) (by decide) (by decide)
  have e123 : ¬ (f 43 = f 62 ∧ f 62 = f 81) :=
    hf 43 (by decide) 62 (by decide) (by decide) (by decide)
  have e130 : ¬ (f 50 = f 56 ∧ f 56 = f 62) :=
    hf 50 (by decide) 56 (by decide) (by decide) (by decide)
  have e135 : ¬ (f 56 = f 59 ∧ f 59 = f 62) :=
    hf 56 (by decide) 59 (by decide) (by decide) (by decide)
  have e140 : ¬ (f 58 = f 82 ∧ f 82 = f 106) :=
    hf 58 (by decide) 82 (by decide) (by decide) (by decide)
  have e141 : ¬ (f 58 = f 84 ∧ f 84 = f 110) :=
    hf 58 (by decide) 84 (by decide) (by decide) (by decide)
  have e146 : ¬ (f 61 = f 82 ∧ f 82 = f 103) :=
    hf 61 (by decide) 82 (by decide) (by decide) (by decide)
  have e163 : ¬ (f 82 = f 92 ∧ f 92 = f 102) :=
    hf 82 (by decide) 92 (by decide) (by decide) (by decide)
  have e165 : ¬ (f 82 = f 96 ∧ f 96 = f 110) :=
    hf 82 (by decide) 96 (by decide) (by decide) (by decide)
  have e174 : ¬ (f 96 = f 103 ∧ f 103 = f 110) :=
    hf 96 (by decide) 103 (by decide) (by decide) (by decide)
  have e177 : ¬ (f 102 = f 106 ∧ f 106 = f 110) :=
    hf 102 (by decide) 106 (by decide) (by decide) (by decide)
  rcases colors2 (f 2) with h1 | h2
  ·
    have h3 : f 29 = 1 := (colors2 _).resolve_left (forbid1 e16 h1 h0)
    have h4 : f 110 = 1 := (colors2 _).resolve_left (forbid2 e21 h1 h0)
    rcases colors2 (f 30) with h5 | h6
    ·
      have h7 : f 16 = 1 := (colors2 _).resolve_left (forbid1 e13 h1 h5)
      have h10 : f 82 = 1 := (colors2 _).resolve_left (forbid2 e116 h5 h0)
      have h12 : f 63 = 0 := (colors2 _).resolve_right (forbid1 e84 h7 h4)
      have h18 : f 96 = 0 := (colors2 _).resolve_right (forbid1 e165 h10 h4)
      exact e118 ⟨h5.trans h12.symm, h12.trans h18.symm⟩
    ·
      have h23 : f 28 = 0 := (colors2 _).resolve_right (forbid0 e106 h3 h6)
      have h24 : f 84 = 1 := (colors2 _).resolve_left (forbid2 e109 h23 h0)
      have h25 : f 58 = 0 := (colors2 _).resolve_right (forbid0 e141 h24 h4)
      have h26 : f 43 = 1 := (colors2 _).resolve_left (forbid1 e107 h23 h25)
      rcases colors2 (f 8) with h27 | h28
      ·
        have h30 : f 14 = 1 := (colors2 _).resolve_left (forbid2 e10 h1 h27)
        have h33 : f 104 = 1 := (colors2 _).resolve_left (forbid2 e55 h27 h0)
        have h38 : f 59 = 0 := (colors2 _).resolve_right (forbid1 e76 h30 h33)
        have h39 : f 62 = 0 := (colors2 _).resolve_right (forbid1 e77 h30 h4)
        exact e135 ⟨h0.trans h38.symm, h38.trans h39.symm⟩
      ·
        have h54 : f 19 = 0 := (colors2 _).resolve_right (forbid1 e48 h28 h6)
        have h55 : f 50 = 0 := (colors2 _).resolve_right (forbid2 e50 h28 h3)
        have h58 : f 81 = 1 := (colors2 _).resolve_left (forbid2 e89 h54 h55)
        have h65 : f 62 = 1 := (colors2 _).resolve_left (forbid2 e130 h55 h0)
        exact e123 ⟨h26.trans h65.symm, h65.trans h58.symm⟩
  ·
    rcases colors2 (f 30) with h71 | h72
    ·
      have h73 : f 43 = 1 := (colors2 _).resolve_left (forbid1 e115 h71 h0)
      have h74 : f 82 = 1 := (colors2 _).resolve_left (forbid2 e116 h71 h0)
      have h75 : f 84 = 0 := (colors2 _).resolve_right (forbid2 e18 h2 h73)
      have h76 : f 28 = 1 := (colors2 _).resolve_left (forbid0 e109 h0 h75)
      have h77 : f 58 = 0 := (colors2 _).resolve_right (forbid2 e107 h76 h73)
      have h78 : f 110 = 1 := (colors2 _).resolve_left (forbid2 e141 h77 h75)
      have h79 : f 96 = 0 := (colors2 _).resolve_right (forbid1 e165 h74 h78)
      have h80 : f 16 = 1 := (colors2 _).resolve_left (forbid0 e81 h0 h79)
      have h81 : f 63 = 1 := (colors2 _).resolve_left (forbid1 e118 h71 h79)
      exact e84 ⟨h80.trans h81.symm, h81.trans h78.symm⟩
    ·
      have h83 : f 16 = 0 := (colors2 _).resolve_right (forbid1 e13 h2 h72)
      have h84 : f 58 = 0 := (colors2 _).resolve_right (forbid2 e17 h2 h72)
      have h85 : f 96 = 1 := (colors2 _).resolve_left (forbid2 e81 h83 h0)
      have h86 : f 63 = 0 := (colors2 _).resolve_right (forbid1 e118 h72 h85)
      have h87 : f 110 = 1 := (colors2 _).resolve_left (forbid2 e84 h83 h86)
      have h88 : f 82 = 0 := (colors2 _).resolve_right (forbid0 e165 h85 h87)
      have h89 : f 103 = 0 := (colors2 _).resolve_right (forbid1 e174 h85 h87)
      have h90 : f 106 = 1 := (colors2 _).resolve_left (forbid2 e140 h84 h88)
      have h91 : f 61 = 1 := (colors2 _).resolve_left (forbid0 e146 h88 h89)
      have h93 : f 102 = 0 := (colors2 _).resolve_right (forbid0 e177 h90 h87)
      have h95 : f 92 = 0 := (colors2 _).resolve_right (forbid2 e117 h72 h91)
      exact e163 ⟨h88.trans h95.symm, h95.trans h93.symm⟩

theorem chromatic110 : Exact support110 3 :=
  exact_succ (k := 2) upper110 lower110
theorem first_class_size110 : (support110.filter (fun x => coloring110 x = 0)).card = 23 := by decide

#print axioms chromatic110
#print axioms first_class_size110

def support111 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 16, 19, 20, 21, 25, 26, 27, 29, 30, 32, 47, 49, 51, 52, 54, 55, 56, 60, 62, 63, 65, 66, 67, 84, 85, 86, 88, 89, 91, 95, 96, 97, 99, 100, 102, 106, 107, 108, 110, 111] : List ℕ).toFinset

def coloring111 (x : ℕ) : Fin 3 :=
  if (0x48410910000a504a000002290328 : ℕ).testBit x then 0 else
  if (0x940282000000811080014c000400 : ℕ).testBit x then 1 else 2

theorem upper111 : Colorable support111 3 :=
  Or.inr ⟨coloring111, by decide⟩

theorem lower111 : ¬ Colorable support111 2 := by
  apply noTwo_of_fixed 47 (by decide)
  intro f hf h0
  have e14 : ¬ (f 2 = f 27 ∧ f 27 = f 52) :=
    hf 2 (by decide) 27 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 2 = f 29 ∧ f 29 = f 56) :=
    hf 2 (by decide) 29 (by decide) (by decide) (by decide)
  have e23 : ¬ (f 3 = f 6 ∧ f 6 = f 9) :=
    hf 3 (by decide) 6 (by decide) (by decide) (by decide)
  have e25 : ¬ (f 3 = f 25 ∧ f 25 = f 47) :=
    hf 3 (by decide) 25 (by decide) (by decide) (by decide)
  have e27 : ¬ (f 3 = f 27 ∧ f 27 = f 51) :=
    hf 3 (by decide) 27 (by decide) (by decide) (by decide)
  have e28 : ¬ (f 3 = f 29 ∧ f 29 = f 55) :=
    hf 3 (by decide) 29 (by decide) (by decide) (by decide)
  have e29 : ¬ (f 3 = f 47 ∧ f 47 = f 91) :=
    hf 3 (by decide) 47 (by decide) (by decide) (by decide)
  have e30 : ¬ (f 3 = f 49 ∧ f 49 = f 95) :=
    hf 3 (by decide) 49 (by decide) (by decide) (by decide)
  have e32 : ¬ (f 3 = f 55 ∧ f 55 = f 107) :=
    hf 3 (by decide) 55 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 6 = f 19 ∧ f 19 = f 32) :=
    hf 6 (by decide) 19 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 9 = f 19 ∧ f 19 = f 29) :=
    hf 9 (by decide) 19 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 9 = f 32 ∧ f 32 = f 55) :=
    hf 9 (by decide) 32 (by decide) (by decide) (by decide)
  have e63 : ¬ (f 9 = f 47 ∧ f 47 = f 85) :=
    hf 9 (by decide) 47 (by decide) (by decide) (by decide)
  have e65 : ¬ (f 9 = f 52 ∧ f 52 = f 95) :=
    hf 9 (by decide) 52 (by decide) (by decide) (by decide)
  have e83 : ¬ (f 19 = f 52 ∧ f 52 = f 85) :=
    hf 19 (by decide) 52 (by decide) (by decide) (by decide)
  have e85 : ¬ (f 19 = f 55 ∧ f 55 = f 91) :=
    hf 19 (by decide) 55 (by decide) (by decide) (by decide)
  have e95 : ¬ (f 21 = f 25 ∧ f 25 = f 29) :=
    hf 21 (by decide) 25 (by decide) (by decide) (by decide)
  have e98 : ¬ (f 21 = f 60 ∧ f 60 = f 99) :=
    hf 21 (by decide) 60 (by decide) (by decide) (by decide)
  have e102 : ¬ (f 25 = f 55 ∧ f 55 = f 85) :=
    hf 25 (by decide) 55 (by decide) (by decide) (by decide)
  have e112 : ¬ (f 27 = f 47 ∧ f 47 = f 67) :=
    hf 27 (by decide) 47 (by decide) (by decide) (by decide)
  have e117 : ¬ (f 29 = f 47 ∧ f 47 = f 65) :=
    hf 29 (by decide) 47 (by decide) (by decide) (by decide)
  have e118 : ¬ (f 29 = f 60 ∧ f 60 = f 91) :=
    hf 29 (by decide) 60 (by decide) (by decide) (by decide)
  have e130 : ¬ (f 47 = f 51 ∧ f 51 = f 55) :=
    hf 47 (by decide) 51 (by decide) (by decide) (by decide)
  have e131 : ¬ (f 47 = f 55 ∧ f 55 = f 63) :=
    hf 47 (by decide) 55 (by decide) (by decide) (by decide)
  have e132 : ¬ (f 47 = f 56 ∧ f 56 = f 65) :=
    hf 47 (by decide) 56 (by decide) (by decide) (by decide)
  have e134 : ¬ (f 49 = f 52 ∧ f 52 = f 55) :=
    hf 49 (by decide) 52 (by decide) (by decide) (by decide)
  have e138 : ¬ (f 52 = f 56 ∧ f 56 = f 60) :=
    hf 52 (by decide) 56 (by decide) (by decide) (by decide)
  have e141 : ¬ (f 55 = f 60 ∧ f 60 = f 65) :=
    hf 55 (by decide) 60 (by decide) (by decide) (by decide)
  have e148 : ¬ (f 63 = f 65 ∧ f 65 = f 67) :=
    hf 63 (by decide) 65 (by decide) (by decide) (by decide)
  have e173 : ¬ (f 91 = f 99 ∧ f 99 = f 107) :=
    hf 91 (by decide) 99 (by decide) (by decide) (by decide)
  rcases colors2 (f 55) with h1 | h2
  ·
    have h3 : f 51 = 1 := (colors2 _).resolve_left (forbid1 e130 h0 h1)
    have h4 : f 63 = 1 := (colors2 _).resolve_left (forbid2 e131 h0 h1)
    rcases colors2 (f 3) with h5 | h6
    ·
      have h7 : f 25 = 1 := (colors2 _).resolve_left (forbid1 e25 h5 h0)
      have h8 : f 29 = 1 := (colors2 _).resolve_left (forbid1 e28 h5 h1)
      have h9 : f 91 = 1 := (colors2 _).resolve_left (forbid2 e29 h5 h0)
      have h10 : f 107 = 1 := (colors2 _).resolve_left (forbid2 e32 h5 h1)
      have h11 : f 21 = 0 := (colors2 _).resolve_right (forbid0 e95 h7 h8)
      have h14 : f 60 = 0 := (colors2 _).resolve_right (forbid1 e118 h8 h9)
      have h16 : f 99 = 0 := (colors2 _).resolve_right (forbid1 e173 h9 h10)
      exact e98 ⟨h11.trans h14.symm, h14.trans h16.symm⟩
    ·
      have h21 : f 27 = 0 := (colors2 _).resolve_right (forbid1 e27 h6 h3)
      have h23 : f 67 = 1 := (colors2 _).resolve_left (forbid2 e112 h21 h0)
      have h24 : f 65 = 0 := (colors2 _).resolve_right (forbid1 e148 h4 h23)
      have h25 : f 29 = 1 := (colors2 _).resolve_left (forbid0 e117 h0 h24)
      have h26 : f 56 = 1 := (colors2 _).resolve_left (forbid1 e132 h0 h24)
      have h27 : f 60 = 1 := (colors2 _).resolve_left (forbid1 e141 h1 h24)
      have h28 : f 2 = 0 := (colors2 _).resolve_right (forbid0 e15 h25 h26)
      have h33 : f 52 = 0 := (colors2 _).resolve_right (forbid0 e138 h26 h27)
      exact e14 ⟨h28.trans h21.symm, h21.trans h33.symm⟩
  ·
    rcases colors2 (f 3) with h37 | h38
    ·
      have h39 : f 25 = 1 := (colors2 _).resolve_left (forbid1 e25 h37 h0)
      have h40 : f 91 = 1 := (colors2 _).resolve_left (forbid2 e29 h37 h0)
      have h41 : f 85 = 0 := (colors2 _).resolve_right (forbid2 e102 h39 h2)
      have h42 : f 19 = 0 := (colors2 _).resolve_right (forbid0 e85 h2 h40)
      have h43 : f 9 = 1 := (colors2 _).resolve_left (forbid0 e63 h0 h41)
      have h44 : f 52 = 1 := (colors2 _).resolve_left (forbid1 e83 h42 h41)
      have h47 : f 95 = 0 := (colors2 _).resolve_right (forbid2 e65 h43 h44)
      have h48 : f 49 = 0 := (colors2 _).resolve_right (forbid0 e134 h44 h2)
      exact e30 ⟨h37.trans h48.symm, h48.trans h47.symm⟩
    ·
      have h52 : f 29 = 0 := (colors2 _).resolve_right (forbid1 e28 h38 h2)
      have h54 : f 65 = 1 := (colors2 _).resolve_left (forbid2 e117 h52 h0)
      have h55 : f 60 = 0 := (colors2 _).resolve_right (forbid1 e141 h2 h54)
      have h56 : f 91 = 1 := (colors2 _).resolve_left (forbid2 e118 h52 h55)
      have h57 : f 19 = 0 := (colors2 _).resolve_right (forbid0 e85 h2 h56)
      have h58 : f 9 = 1 := (colors2 _).resolve_left (forbid0 e59 h57 h52)
      have h60 : f 6 = 0 := (colors2 _).resolve_right (forbid1 e23 h38 h58)
      have h61 : f 32 = 0 := (colors2 _).resolve_right (forbid1 e62 h58 h2)
      exact e43 ⟨h60.trans h57.symm, h57.trans h61.symm⟩

theorem chromatic111 : Exact support111 3 :=
  exact_succ (k := 2) upper111 lower111
theorem first_class_size111 : (support111.filter (fun x => coloring111 x = 0)).card = 22 := by decide

#print axioms chromatic111
#print axioms first_class_size111

def support112 : Finset ℕ := ([1, 2, 3, 6, 7, 8, 12, 13, 14, 16, 21, 22, 24, 25, 27, 31, 33, 43, 44, 47, 48, 49, 51, 56, 57, 59, 60, 62, 66, 68, 78, 79, 82, 83, 84, 86, 91, 92, 94, 95, 97, 101, 103, 104, 106, 107, 108, 111, 112] : List ℕ).toFinset

def coloring112 (x : ℕ) : Fin 3 :=
  if (0xca250508000110318008a610108 : ℕ).testBit x then 0 else
  if (0x11000080c40004a00800001006080 : ℕ).testBit x then 1 else 2

theorem upper112 : Colorable support112 3 :=
  Or.inr ⟨coloring112, by decide⟩

theorem lower112 : ¬ Colorable support112 2 := by
  apply noTwo_of_fixed 111 (by decide)
  intro f hf h0
  have e2 : ¬ (f 1 = f 13 ∧ f 13 = f 25) :=
    hf 1 (by decide) 13 (by decide) (by decide) (by decide)
  have e10 : ¬ (f 1 = f 51 ∧ f 51 = f 101) :=
    hf 1 (by decide) 51 (by decide) (by decide) (by decide)
  have e23 : ¬ (f 3 = f 8 ∧ f 8 = f 13) :=
    hf 3 (by decide) 8 (by decide) (by decide) (by decide)
  have e32 : ¬ (f 3 = f 57 ∧ f 57 = f 111) :=
    hf 3 (by decide) 57 (by decide) (by decide) (by decide)
  have e33 : ¬ (f 6 = f 7 ∧ f 7 = f 8) :=
    hf 6 (by decide) 7 (by decide) (by decide) (by decide)
  have e41 : ¬ (f 6 = f 56 ∧ f 56 = f 106) :=
    hf 6 (by decide) 56 (by decide) (by decide) (by decide)
  have e52 : ¬ (f 7 = f 57 ∧ f 57 = f 107) :=
    hf 7 (by decide) 57 (by decide) (by decide) (by decide)
  have e60 : ¬ (f 8 = f 57 ∧ f 57 = f 106) :=
    hf 8 (by decide) 57 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 12 = f 13 ∧ f 13 = f 14) :=
    hf 12 (by decide) 13 (by decide) (by decide) (by decide)
  have e65 : ¬ (f 12 = f 48 ∧ f 48 = f 84) :=
    hf 12 (by decide) 48 (by decide) (by decide) (by decide)
  have e72 : ¬ (f 13 = f 48 ∧ f 48 = f 83) :=
    hf 13 (by decide) 48 (by decide) (by decide) (by decide)
  have e73 : ¬ (f 13 = f 57 ∧ f 57 = f 101) :=
    hf 13 (by decide) 57 (by decide) (by decide) (by decide)
  have e74 : ¬ (f 13 = f 60 ∧ f 60 = f 107) :=
    hf 13 (by decide) 60 (by decide) (by decide) (by decide)
  have e75 : ¬ (f 13 = f 62 ∧ f 62 = f 111) :=
    hf 13 (by decide) 62 (by decide) (by decide) (by decide)
  have e76 : ¬ (f 14 = f 31 ∧ f 31 = f 48) :=
    hf 14 (by decide) 31 (by decide) (by decide) (by decide)
  have e100 : ¬ (f 25 = f 60 ∧ f 60 = f 95) :=
    hf 25 (by decide) 60 (by decide) (by decide) (by decide)
  have e107 : ¬ (f 31 = f 57 ∧ f 57 = f 83) :=
    hf 31 (by decide) 57 (by decide) (by decide) (by decide)
  have e109 : ¬ (f 33 = f 56 ∧ f 56 = f 79) :=
    hf 33 (by decide) 56 (by decide) (by decide) (by decide)
  have e110 : ¬ (f 33 = f 62 ∧ f 62 = f 91) :=
    hf 33 (by decide) 62 (by decide) (by decide) (by decide)
  have e111 : ¬ (f 33 = f 68 ∧ f 68 = f 103) :=
    hf 33 (by decide) 68 (by decide) (by decide) (by decide)
  have e125 : ¬ (f 51 = f 79 ∧ f 79 = f 107) :=
    hf 51 (by decide) 79 (by decide) (by decide) (by decide)
  have e127 : ¬ (f 56 = f 62 ∧ f 62 = f 68) :=
    hf 56 (by decide) 62 (by decide) (by decide) (by decide)
  have e128 : ¬ (f 56 = f 82 ∧ f 82 = f 108) :=
    hf 56 (by decide) 82 (by decide) (by decide) (by decide)
  have e131 : ¬ (f 57 = f 79 ∧ f 79 = f 101) :=
    hf 57 (by decide) 79 (by decide) (by decide) (by decide)
  have e132 : ¬ (f 57 = f 82 ∧ f 82 = f 107) :=
    hf 57 (by decide) 82 (by decide) (by decide) (by decide)
  have e133 : ¬ (f 57 = f 84 ∧ f 84 = f 111) :=
    hf 57 (by decide) 84 (by decide) (by decide) (by decide)
  have e136 : ¬ (f 60 = f 82 ∧ f 82 = f 104) :=
    hf 60 (by decide) 82 (by decide) (by decide) (by decide)
  have e138 : ¬ (f 60 = f 84 ∧ f 84 = f 108) :=
    hf 60 (by decide) 84 (by decide) (by decide) (by decide)
  have e141 : ¬ (f 62 = f 83 ∧ f 83 = f 104) :=
    hf 62 (by decide) 83 (by decide) (by decide) (by decide)
  have e142 : ¬ (f 62 = f 84 ∧ f 84 = f 106) :=
    hf 62 (by decide) 84 (by decide) (by decide) (by decide)
  have e151 : ¬ (f 79 = f 91 ∧ f 91 = f 103) :=
    hf 79 (by decide) 91 (by decide) (by decide) (by decide)
  have e152 : ¬ (f 79 = f 95 ∧ f 95 = f 111) :=
    hf 79 (by decide) 95 (by decide) (by decide) (by decide)
  have e153 : ¬ (f 82 = f 83 ∧ f 83 = f 84) :=
    hf 82 (by decide) 83 (by decide) (by decide) (by decide)
  have e162 : ¬ (f 84 = f 95 ∧ f 95 = f 106) :=
    hf 84 (by decide) 95 (by decide) (by decide) (by decide)
  have e163 : ¬ (f 86 = f 95 ∧ f 95 = f 104) :=
    hf 86 (by decide) 95 (by decide) (by decide) (by decide)
  have e164 : ¬ (f 86 = f 97 ∧ f 97 = f 108) :=
    hf 86 (by decide) 97 (by decide) (by decide) (by decide)
  have e166 : ¬ (f 91 = f 97 ∧ f 97 = f 103) :=
    hf 91 (by decide) 97 (by decide) (by decide) (by decide)
  have e167 : ¬ (f 91 = f 101 ∧ f 101 = f 111) :=
    hf 91 (by decide) 101 (by decide) (by decide) (by decide)
  have e170 : ¬ (f 95 = f 101 ∧ f 101 = f 107) :=
    hf 95 (by decide) 101 (by decide) (by decide) (by decide)
  have e171 : ¬ (f 95 = f 103 ∧ f 103 = f 111) :=
    hf 95 (by decide) 103 (by decide) (by decide) (by decide)
  have e173 : ¬ (f 101 = f 104 ∧ f 104 = f 107) :=
    hf 101 (by decide) 104 (by decide) (by decide) (by decide)
  have e174 : ¬ (f 101 = f 106 ∧ f 106 = f 111) :=
    hf 101 (by decide) 106 (by decide) (by decide) (by decide)
  have e175 : ¬ (f 103 = f 107 ∧ f 107 = f 111) :=
    hf 103 (by decide) 107 (by decide) (by decide) (by decide)
  have e176 : ¬ (f 104 = f 106 ∧ f 106 = f 108) :=
    hf 104 (by decide) 106 (by decide) (by decide) (by decide)
  have e178 : ¬ (f 106 = f 107 ∧ f 107 = f 108) :=
    hf 106 (by decide) 107 (by decide) (by decide) (by decide)
  rcases colors2 (f 57) with h1 | h2
  ·
    have h3 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e32 h1 h0)
    have h4 : f 84 = 1 := (colors2 _).resolve_left (forbid1 e133 h1 h0)
    rcases colors2 (f 106) with h5 | h6
    ·
      have h7 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e60 h1 h5)
      have h9 : f 13 = 0 := (colors2 _).resolve_right (forbid2 e23 h3 h7)
      have h10 : f 62 = 1 := (colors2 _).resolve_left (forbid1 e75 h9 h0)
      rcases colors2 (f 83) with h11 | h12
      ·
        have h13 : f 48 = 1 := (colors2 _).resolve_left (forbid1 e72 h9 h11)
        have h14 : f 31 = 1 := (colors2 _).resolve_left (forbid0 e107 h1 h11)
        have h17 : f 12 = 0 := (colors2 _).resolve_right (forbid0 e65 h13 h4)
        have h18 : f 14 = 0 := (colors2 _).resolve_right (forbid0 e76 h14 h13)
        exact e62 ⟨h17.trans h9.symm, h9.trans h18.symm⟩
      ·
        have h28 : f 104 = 0 := (colors2 _).resolve_right (forbid2 e141 h10 h12)
        have h29 : f 82 = 0 := (colors2 _).resolve_right (forbid0 e153 h12 h4)
        have h31 : f 60 = 1 := (colors2 _).resolve_left (forbid0 e136 h29 h28)
        have h33 : f 108 = 1 := (colors2 _).resolve_left (forbid2 e176 h28 h5)
        exact e138 ⟨h31.trans h4.symm, h4.trans h33.symm⟩
    ·
      have h40 : f 62 = 0 := (colors2 _).resolve_right (forbid0 e142 h4 h6)
      have h41 : f 95 = 0 := (colors2 _).resolve_right (forbid1 e162 h4 h6)
      have h43 : f 79 = 1 := (colors2 _).resolve_left (forbid0 e152 h41 h0)
      have h44 : f 103 = 1 := (colors2 _).resolve_left (forbid1 e171 h41 h0)
      have h46 : f 91 = 0 := (colors2 _).resolve_right (forbid1 e151 h43 h44)
      have h47 : f 33 = 1 := (colors2 _).resolve_left (forbid0 e110 h40 h46)
      have h49 : f 56 = 0 := (colors2 _).resolve_right (forbid1 e109 h47 h43)
      have h50 : f 68 = 0 := (colors2 _).resolve_right (forbid1 e111 h47 h44)
      exact e127 ⟨h49.trans h40.symm, h40.trans h50.symm⟩
  ·
    rcases colors2 (f 101) with h56 | h57
    ·
      have h58 : f 91 = 1 := (colors2 _).resolve_left (forbid0 e167 h56 h0)
      have h59 : f 106 = 1 := (colors2 _).resolve_left (forbid1 e174 h56 h0)
      have h60 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e60 h2 h59)
      rcases colors2 (f 107) with h61 | h62
      ·
        have h63 : f 95 = 1 := (colors2 _).resolve_left (forbid0 e170 h56 h61)
        have h64 : f 104 = 1 := (colors2 _).resolve_left (forbid1 e173 h56 h61)
        have h65 : f 103 = 1 := (colors2 _).resolve_left (forbid0 e175 h61 h0)
        have h67 : f 86 = 0 := (colors2 _).resolve_right (forbid0 e163 h63 h64)
        have h69 : f 108 = 0 := (colors2 _).resolve_right (forbid2 e176 h64 h59)
        have h71 : f 97 = 0 := (colors2 _).resolve_right (forbid1 e166 h58 h65)
        exact e164 ⟨h67.trans h71.symm, h71.trans h69.symm⟩
      ·
        have h76 : f 7 = 0 := (colors2 _).resolve_right (forbid0 e52 h2 h62)
        have h77 : f 82 = 0 := (colors2 _).resolve_right (forbid1 e132 h2 h62)
        have h78 : f 108 = 0 := (colors2 _).resolve_right (forbid2 e178 h59 h62)
        have h79 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e33 h76 h60)
        have h81 : f 56 = 1 := (colors2 _).resolve_left (forbid0 e128 h77 h78)
        exact e41 ⟨h79.trans h81.symm, h81.trans h59.symm⟩
    ·
      have h85 : f 13 = 0 := (colors2 _).resolve_right (forbid0 e73 h2 h57)
      have h86 : f 79 = 0 := (colors2 _).resolve_right (forbid1 e131 h2 h57)
      have h89 : f 95 = 1 := (colors2 _).resolve_left (forbid1 e152 h86 h0)
      have h90 : f 107 = 0 := (colors2 _).resolve_right (forbid2 e170 h89 h57)
      have h91 : f 60 = 1 := (colors2 _).resolve_left (forbid1 e74 h85 h90)
      have h92 : f 51 = 1 := (colors2 _).resolve_left (forbid0 e125 h86 h90)
      have h94 : f 25 = 0 := (colors2 _).resolve_right (forbid0 e100 h91 h89)
      have h95 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e10 h92 h57)
      exact e2 ⟨h95.trans h85.symm, h85.trans h94.symm⟩

theorem chromatic112 : Exact support112 3 :=
  exact_succ (k := 2) upper112 lower112
theorem first_class_size112 : (support112.filter (fun x => coloring112 x = 0)).card = 24 := by decide

#print axioms chromatic112
#print axioms first_class_size112

def support113 : Finset ℕ := ([1, 3, 4, 5, 8, 9, 10, 14, 15, 16, 18, 23, 24, 26, 27, 29, 33, 35, 45, 46, 49, 50, 51, 53, 58, 59, 61, 62, 64, 68, 70, 80, 81, 84, 85, 86, 88, 93, 94, 96, 97, 99, 103, 105, 106, 108, 109, 110, 113] : List ℕ).toFinset

def coloring113 (x : ℕ) : Fin 3 :=
  if (0x328941420040440c200229840420 : ℕ).testBit x then 0 else
  if (0x4000203000012022000004018300 : ℕ).testBit x then 1 else 2

theorem upper113 : Colorable support113 3 :=
  Or.inr ⟨coloring113, by decide⟩

theorem lower113 : ¬ Colorable support113 2 := by
  apply noTwo_of_fixed 113 (by decide)
  intro f hf h0
  have e2 : ¬ (f 1 = f 8 ∧ f 8 = f 15) :=
    hf 1 (by decide) 8 (by decide) (by decide) (by decide)
  have e4 : ¬ (f 1 = f 15 ∧ f 15 = f 29) :=
    hf 1 (by decide) 15 (by decide) (by decide) (by decide)
  have e9 : ¬ (f 1 = f 49 ∧ f 49 = f 97) :=
    hf 1 (by decide) 49 (by decide) (by decide) (by decide)
  have e10 : ¬ (f 1 = f 50 ∧ f 50 = f 99) :=
    hf 1 (by decide) 50 (by decide) (by decide) (by decide)
  have e34 : ¬ (f 5 = f 10 ∧ f 10 = f 15) :=
    hf 5 (by decide) 10 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 5 = f 59 ∧ f 59 = f 113) :=
    hf 5 (by decide) 59 (by decide) (by decide) (by decide)
  have e44 : ¬ (f 8 = f 9 ∧ f 9 = f 10) :=
    hf 8 (by decide) 9 (by decide) (by decide) (by decide)
  have e47 : ¬ (f 8 = f 29 ∧ f 29 = f 50) :=
    hf 8 (by decide) 29 (by decide) (by decide) (by decide)
  have e52 : ¬ (f 8 = f 58 ∧ f 58 = f 108) :=
    hf 8 (by decide) 58 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 9 = f 59 ∧ f 59 = f 109) :=
    hf 9 (by decide) 59 (by decide) (by decide) (by decide)
  have e70 : ¬ (f 10 = f 59 ∧ f 59 = f 108) :=
    hf 10 (by decide) 59 (by decide) (by decide) (by decide)
  have e80 : ¬ (f 15 = f 50 ∧ f 50 = f 85) :=
    hf 15 (by decide) 50 (by decide) (by decide) (by decide)
  have e81 : ¬ (f 15 = f 59 ∧ f 59 = f 103) :=
    hf 15 (by decide) 59 (by decide) (by decide) (by decide)
  have e83 : ¬ (f 15 = f 64 ∧ f 64 = f 113) :=
    hf 15 (by decide) 64 (by decide) (by decide) (by decide)
  have e112 : ¬ (f 29 = f 64 ∧ f 64 = f 99) :=
    hf 29 (by decide) 64 (by decide) (by decide) (by decide)
  have e116 : ¬ (f 35 = f 58 ∧ f 58 = f 81) :=
    hf 35 (by decide) 58 (by decide) (by decide) (by decide)
  have e117 : ¬ (f 35 = f 64 ∧ f 64 = f 93) :=
    hf 35 (by decide) 64 (by decide) (by decide) (by decide)
  have e118 : ¬ (f 35 = f 70 ∧ f 70 = f 105) :=
    hf 35 (by decide) 70 (by decide) (by decide) (by decide)
  have e125 : ¬ (f 49 = f 81 ∧ f 81 = f 113) :=
    hf 49 (by decide) 81 (by decide) (by decide) (by decide)
  have e133 : ¬ (f 58 = f 64 ∧ f 64 = f 70) :=
    hf 58 (by decide) 64 (by decide) (by decide) (by decide)
  have e134 : ¬ (f 58 = f 84 ∧ f 84 = f 110) :=
    hf 58 (by decide) 84 (by decide) (by decide) (by decide)
  have e136 : ¬ (f 59 = f 81 ∧ f 81 = f 103) :=
    hf 59 (by decide) 81 (by decide) (by decide) (by decide)
  have e137 : ¬ (f 59 = f 84 ∧ f 84 = f 109) :=
    hf 59 (by decide) 84 (by decide) (by decide) (by decide)
  have e138 : ¬ (f 59 = f 86 ∧ f 86 = f 113) :=
    hf 59 (by decide) 86 (by decide) (by decide) (by decide)
  have e141 : ¬ (f 62 = f 84 ∧ f 84 = f 106) :=
    hf 62 (by decide) 84 (by decide) (by decide) (by decide)
  have e143 : ¬ (f 62 = f 86 ∧ f 86 = f 110) :=
    hf 62 (by decide) 86 (by decide) (by decide) (by decide)
  have e145 : ¬ (f 64 = f 85 ∧ f 85 = f 106) :=
    hf 64 (by decide) 85 (by decide) (by decide) (by decide)
  have e146 : ¬ (f 64 = f 86 ∧ f 86 = f 108) :=
    hf 64 (by decide) 86 (by decide) (by decide) (by decide)
  have e154 : ¬ (f 81 = f 93 ∧ f 93 = f 105) :=
    hf 81 (by decide) 93 (by decide) (by decide) (by decide)
  have e155 : ¬ (f 81 = f 97 ∧ f 97 = f 113) :=
    hf 81 (by decide) 97 (by decide) (by decide) (by decide)
  have e156 : ¬ (f 84 = f 85 ∧ f 85 = f 86) :=
    hf 84 (by decide) 85 (by decide) (by decide) (by decide)
  have e162 : ¬ (f 85 = f 99 ∧ f 99 = f 113) :=
    hf 85 (by decide) 99 (by decide) (by decide) (by decide)
  have e164 : ¬ (f 86 = f 97 ∧ f 97 = f 108) :=
    hf 86 (by decide) 97 (by decide) (by decide) (by decide)
  have e165 : ¬ (f 88 = f 97 ∧ f 97 = f 106) :=
    hf 88 (by decide) 97 (by decide) (by decide) (by decide)
  have e166 : ¬ (f 88 = f 99 ∧ f 99 = f 110) :=
    hf 88 (by decide) 99 (by decide) (by decide) (by decide)
  have e168 : ¬ (f 93 = f 99 ∧ f 99 = f 105) :=
    hf 93 (by decide) 99 (by decide) (by decide) (by decide)
  have e169 : ¬ (f 93 = f 103 ∧ f 103 = f 113) :=
    hf 93 (by decide) 103 (by decide) (by decide) (by decide)
  have e171 : ¬ (f 97 = f 103 ∧ f 103 = f 109) :=
    hf 97 (by decide) 103 (by decide) (by decide) (by decide)
  have e172 : ¬ (f 97 = f 105 ∧ f 105 = f 113) :=
    hf 97 (by decide) 105 (by decide) (by decide) (by decide)
  have e174 : ¬ (f 103 = f 106 ∧ f 106 = f 109) :=
    hf 103 (by decide) 106 (by decide) (by decide) (by decide)
  have e175 : ¬ (f 103 = f 108 ∧ f 108 = f 113) :=
    hf 103 (by decide) 108 (by decide) (by decide) (by decide)
  have e176 : ¬ (f 105 = f 109 ∧ f 109 = f 113) :=
    hf 105 (by decide) 109 (by decide) (by decide) (by decide)
  have e177 : ¬ (f 106 = f 108 ∧ f 108 = f 110) :=
    hf 106 (by decide) 108 (by decide) (by decide) (by decide)
  have e178 : ¬ (f 108 = f 109 ∧ f 109 = f 110) :=
    hf 108 (by decide) 109 (by decide) (by decide) (by decide)
  rcases colors2 (f 59) with h1 | h2
  ·
    have h3 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e43 h1 h0)
    have h4 : f 86 = 1 := (colors2 _).resolve_left (forbid1 e138 h1 h0)
    rcases colors2 (f 108) with h5 | h6
    ·
      have h7 : f 10 = 1 := (colors2 _).resolve_left (forbid0 e70 h1 h5)
      have h9 : f 15 = 0 := (colors2 _).resolve_right (forbid2 e34 h3 h7)
      have h10 : f 64 = 1 := (colors2 _).resolve_left (forbid1 e83 h9 h0)
      rcases colors2 (f 85) with h11 | h12
      ·
        have h13 : f 50 = 1 := (colors2 _).resolve_left (forbid1 e80 h9 h11)
        have h16 : f 99 = 1 := (colors2 _).resolve_left (forbid1 e162 h11 h0)
        have h17 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e10 h13 h16)
        have h24 : f 29 = 0 := (colors2 _).resolve_right (forbid0 e112 h10 h16)
        exact e4 ⟨h17.trans h9.symm, h9.trans h24.symm⟩
      ·
        have h28 : f 106 = 0 := (colors2 _).resolve_right (forbid2 e145 h10 h12)
        have h29 : f 84 = 0 := (colors2 _).resolve_right (forbid0 e156 h12 h4)
        have h31 : f 62 = 1 := (colors2 _).resolve_left (forbid0 e141 h29 h28)
        have h33 : f 110 = 1 := (colors2 _).resolve_left (forbid2 e177 h28 h5)
        exact e143 ⟨h31.trans h4.symm, h4.trans h33.symm⟩
    ·
      have h39 : f 64 = 0 := (colors2 _).resolve_right (forbid0 e146 h4 h6)
      have h40 : f 97 = 0 := (colors2 _).resolve_right (forbid1 e164 h4 h6)
      have h42 : f 81 = 1 := (colors2 _).resolve_left (forbid0 e155 h40 h0)
      have h43 : f 105 = 1 := (colors2 _).resolve_left (forbid1 e172 h40 h0)
      have h45 : f 93 = 0 := (colors2 _).resolve_right (forbid1 e154 h42 h43)
      have h46 : f 35 = 1 := (colors2 _).resolve_left (forbid0 e117 h39 h45)
      have h48 : f 58 = 0 := (colors2 _).resolve_right (forbid1 e116 h46 h42)
      have h49 : f 70 = 0 := (colors2 _).resolve_right (forbid1 e118 h46 h43)
      exact e133 ⟨h48.trans h39.symm, h39.trans h49.symm⟩
  ·
    rcases colors2 (f 103) with h55 | h56
    ·
      have h57 : f 93 = 1 := (colors2 _).resolve_left (forbid0 e169 h55 h0)
      have h58 : f 108 = 1 := (colors2 _).resolve_left (forbid1 e175 h55 h0)
      have h59 : f 10 = 0 := (colors2 _).resolve_right (forbid0 e70 h2 h58)
      rcases colors2 (f 109) with h60 | h61
      ·
        have h62 : f 97 = 1 := (colors2 _).resolve_left (forbid0 e171 h55 h60)
        have h63 : f 106 = 1 := (colors2 _).resolve_left (forbid1 e174 h55 h60)
        have h64 : f 105 = 1 := (colors2 _).resolve_left (forbid0 e176 h60 h0)
        have h66 : f 88 = 0 := (colors2 _).resolve_right (forbid0 e165 h62 h63)
        have h68 : f 110 = 0 := (colors2 _).resolve_right (forbid2 e177 h63 h58)
        have h70 : f 99 = 0 := (colors2 _).resolve_right (forbid1 e168 h57 h64)
        exact e166 ⟨h66.trans h70.symm, h70.trans h68.symm⟩
      ·
        have h75 : f 9 = 0 := (colors2 _).resolve_right (forbid0 e62 h2 h61)
        have h76 : f 84 = 0 := (colors2 _).resolve_right (forbid1 e137 h2 h61)
        have h77 : f 110 = 0 := (colors2 _).resolve_right (forbid2 e178 h58 h61)
        have h78 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e44 h75 h59)
        have h80 : f 58 = 1 := (colors2 _).resolve_left (forbid0 e134 h76 h77)
        exact e52 ⟨h78.trans h80.symm, h80.trans h58.symm⟩
    ·
      have h84 : f 15 = 0 := (colors2 _).resolve_right (forbid0 e81 h2 h56)
      have h85 : f 81 = 0 := (colors2 _).resolve_right (forbid1 e136 h2 h56)
      have h86 : f 64 = 1 := (colors2 _).resolve_left (forbid1 e83 h84 h0)
      have h87 : f 49 = 1 := (colors2 _).resolve_left (forbid0 e125 h85 h0)
      have h88 : f 97 = 1 := (colors2 _).resolve_left (forbid1 e155 h85 h0)
      have h89 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e9 h87 h88)
      have h91 : f 8 = 1 := (colors2 _).resolve_left (forbid1 e2 h89 h84)
      have h92 : f 29 = 1 := (colors2 _).resolve_left (forbid2 e4 h89 h84)
      have h96 : f 50 = 0 := (colors2 _).resolve_right (forbid2 e47 h91 h92)
      have h101 : f 99 = 0 := (colors2 _).resolve_right (forbid2 e112 h92 h86)
      exact e10 ⟨h89.trans h96.symm, h96.trans h101.symm⟩

theorem chromatic113 : Exact support113 3 :=
  exact_succ (k := 2) upper113 lower113
theorem first_class_size113 : (support113.filter (fun x => coloring113 x = 0)).card = 24 := by decide

#print axioms chromatic113
#print axioms first_class_size113

def support114 : Finset ℕ := ([1, 2, 5, 6, 7, 9, 10, 12, 16, 18, 19, 21, 22, 27, 29, 30, 31, 34, 35, 45, 47, 51, 53, 54, 56, 57, 62, 64, 65, 66, 69, 70, 80, 82, 86, 88, 89, 91, 92, 97, 99, 100, 101, 104, 105, 106, 110, 111, 112, 114] : List ℕ).toFinset

def coloring114 (x : ℕ) : Fin 3 :=
  if (0x583200245006240008000c06002c6 : ℕ).testBit x then 0 else
  if (0x4400190000000308000820051020 : ℕ).testBit x then 1 else 2

theorem upper114 : Colorable support114 3 :=
  Or.inr ⟨coloring114, by decide⟩

theorem lower114 : ¬ Colorable support114 2 := by
  apply noTwo_of_fixed 2 (by decide)
  intro f hf h0
  have e11 : ¬ (f 2 = f 6 ∧ f 6 = f 10) :=
    hf 2 (by decide) 6 (by decide) (by decide) (by decide)
  have e12 : ¬ (f 2 = f 7 ∧ f 7 = f 12) :=
    hf 2 (by decide) 7 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 2 = f 12 ∧ f 12 = f 22) :=
    hf 2 (by decide) 12 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 2 = f 16 ∧ f 16 = f 30) :=
    hf 2 (by decide) 16 (by decide) (by decide) (by decide)
  have e17 : ¬ (f 2 = f 18 ∧ f 18 = f 34) :=
    hf 2 (by decide) 18 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 2 = f 29 ∧ f 29 = f 56) :=
    hf 2 (by decide) 29 (by decide) (by decide) (by decide)
  have e19 : ¬ (f 2 = f 34 ∧ f 34 = f 66) :=
    hf 2 (by decide) 34 (by decide) (by decide) (by decide)
  have e22 : ¬ (f 2 = f 51 ∧ f 51 = f 100) :=
    hf 2 (by decide) 51 (by decide) (by decide) (by decide)
  have e25 : ¬ (f 2 = f 56 ∧ f 56 = f 110) :=
    hf 2 (by decide) 56 (by decide) (by decide) (by decide)
  have e27 : ¬ (f 5 = f 6 ∧ f 6 = f 7) :=
    hf 5 (by decide) 6 (by decide) (by decide) (by decide)
  have e28 : ¬ (f 5 = f 7 ∧ f 7 = f 9) :=
    hf 5 (by decide) 7 (by decide) (by decide) (by decide)
  have e29 : ¬ (f 5 = f 12 ∧ f 12 = f 19) :=
    hf 5 (by decide) 12 (by decide) (by decide) (by decide)
  have e30 : ¬ (f 5 = f 16 ∧ f 16 = f 27) :=
    hf 5 (by decide) 16 (by decide) (by decide) (by decide)
  have e31 : ¬ (f 5 = f 18 ∧ f 18 = f 31) :=
    hf 5 (by decide) 18 (by decide) (by decide) (by decide)
  have e38 : ¬ (f 6 = f 9 ∧ f 9 = f 12) :=
    hf 6 (by decide) 9 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 6 = f 12 ∧ f 12 = f 18) :=
    hf 6 (by decide) 12 (by decide) (by decide) (by decide)
  have e40 : ¬ (f 6 = f 18 ∧ f 18 = f 30) :=
    hf 6 (by decide) 18 (by decide) (by decide) (by decide)
  have e42 : ¬ (f 6 = f 31 ∧ f 31 = f 56) :=
    hf 6 (by decide) 31 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 6 = f 34 ∧ f 34 = f 62) :=
    hf 6 (by decide) 34 (by decide) (by decide) (by decide)
  have e47 : ¬ (f 6 = f 56 ∧ f 56 = f 106) :=
    hf 6 (by decide) 56 (by decide) (by decide) (by decide)
  have e48 : ¬ (f 7 = f 18 ∧ f 18 = f 29) :=
    hf 7 (by decide) 18 (by decide) (by decide) (by decide)
  have e57 : ¬ (f 9 = f 18 ∧ f 18 = f 27) :=
    hf 9 (by decide) 18 (by decide) (by decide) (by decide)
  have e66 : ¬ (f 10 = f 16 ∧ f 16 = f 22) :=
    hf 10 (by decide) 16 (by decide) (by decide) (by decide)
  have e69 : ¬ (f 10 = f 51 ∧ f 51 = f 92) :=
    hf 10 (by decide) 51 (by decide) (by decide) (by decide)
  have e73 : ¬ (f 12 = f 34 ∧ f 34 = f 56) :=
    hf 12 (by decide) 34 (by decide) (by decide) (by decide)
  have e75 : ¬ (f 12 = f 56 ∧ f 56 = f 100) :=
    hf 12 (by decide) 56 (by decide) (by decide) (by decide)
  have e77 : ¬ (f 16 = f 19 ∧ f 19 = f 22) :=
    hf 16 (by decide) 19 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 18 = f 62 ∧ f 62 = f 106) :=
    hf 18 (by decide) 62 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 18 = f 66 ∧ f 66 = f 114) :=
    hf 18 (by decide) 66 (by decide) (by decide) (by decide)
  have e123 : ¬ (f 34 = f 70 ∧ f 70 = f 106) :=
    hf 34 (by decide) 70 (by decide) (by decide) (by decide)
  have e141 : ¬ (f 62 = f 66 ∧ f 66 = f 70) :=
    hf 62 (by decide) 66 (by decide) (by decide) (by decide)
  have e151 : ¬ (f 66 = f 88 ∧ f 88 = f 110) :=
    hf 66 (by decide) 88 (by decide) (by decide) (by decide)
  have e156 : ¬ (f 70 = f 92 ∧ f 92 = f 114) :=
    hf 70 (by decide) 92 (by decide) (by decide) (by decide)
  have e168 : ¬ (f 88 = f 101 ∧ f 101 = f 114) :=
    hf 88 (by decide) 101 (by decide) (by decide) (by decide)
  have e173 : ¬ (f 92 = f 101 ∧ f 101 = f 110) :=
    hf 92 (by decide) 101 (by decide) (by decide) (by decide)
  have e183 : ¬ (f 106 = f 110 ∧ f 110 = f 114) :=
    hf 106 (by decide) 110 (by decide) (by decide) (by decide)
  rcases colors2 (f 56) with h1 | h2
  ·
    have h3 : f 29 = 1 := (colors2 _).resolve_left (forbid1 e18 h0 h1)
    have h4 : f 110 = 1 := (colors2 _).resolve_left (forbid2 e25 h0 h1)
    rcases colors2 (f 18) with h5 | h6
    ·
      have h8 : f 34 = 1 := (colors2 _).resolve_left (forbid2 e17 h0 h5)
      rcases colors2 (f 106) with h11 | h12
      ·
        have h14 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e47 h1 h11)
        have h15 : f 62 = 1 := (colors2 _).resolve_left (forbid1 e84 h5 h11)
        exact e43 ⟨h14.trans h8.symm, h8.trans h15.symm⟩
      ·
        have h21 : f 70 = 0 := (colors2 _).resolve_right (forbid1 e123 h8 h12)
        have h22 : f 114 = 0 := (colors2 _).resolve_right (forbid2 e183 h12 h4)
        have h23 : f 92 = 1 := (colors2 _).resolve_left (forbid1 e156 h21 h22)
        have h24 : f 66 = 1 := (colors2 _).resolve_left (forbid1 e87 h5 h22)
        have h27 : f 101 = 0 := (colors2 _).resolve_right (forbid1 e173 h23 h4)
        have h29 : f 88 = 0 := (colors2 _).resolve_right (forbid1 e151 h24 h4)
        exact e168 ⟨h29.trans h27.symm, h27.trans h22.symm⟩
    ·
      have h37 : f 7 = 0 := (colors2 _).resolve_right (forbid0 e48 h6 h3)
      have h39 : f 12 = 1 := (colors2 _).resolve_left (forbid2 e12 h0 h37)
      have h41 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e39 h39 h6)
      have h44 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e27 h41 h37)
      have h45 : f 31 = 1 := (colors2 _).resolve_left (forbid1 e42 h41 h1)
      exact e31 ⟨h44.trans h6.symm, h6.trans h45.symm⟩
  ·
    rcases colors2 (f 12) with h53 | h54
    ·
      have h55 : f 7 = 1 := (colors2 _).resolve_left (forbid1 e12 h0 h53)
      have h56 : f 22 = 1 := (colors2 _).resolve_left (forbid2 e15 h0 h53)
      rcases colors2 (f 6) with h58 | h59
      ·
        have h60 : f 10 = 1 := (colors2 _).resolve_left (forbid2 e11 h0 h58)
        have h61 : f 9 = 1 := (colors2 _).resolve_left (forbid1 e38 h58 h53)
        have h62 : f 18 = 1 := (colors2 _).resolve_left (forbid2 e39 h58 h53)
        have h63 : f 16 = 0 := (colors2 _).resolve_right (forbid1 e66 h60 h56)
        have h65 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e28 h55 h61)
        have h66 : f 27 = 0 := (colors2 _).resolve_right (forbid2 e57 h61 h62)
        exact e30 ⟨h65.trans h63.symm, h63.trans h66.symm⟩
      ·
        have h70 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e27 h59 h55)
        have h71 : f 31 = 0 := (colors2 _).resolve_right (forbid1 e42 h59 h2)
        have h73 : f 19 = 1 := (colors2 _).resolve_left (forbid2 e29 h70 h53)
        have h74 : f 18 = 1 := (colors2 _).resolve_left (forbid1 e31 h70 h71)
        have h78 : f 16 = 0 := (colors2 _).resolve_right (forbid0 e77 h73 h56)
        have h80 : f 30 = 0 := (colors2 _).resolve_right (forbid2 e40 h59 h74)
        exact e16 ⟨h0.trans h78.symm, h78.trans h80.symm⟩
    ·
      have h90 : f 34 = 0 := (colors2 _).resolve_right (forbid1 e73 h54 h2)
      have h91 : f 100 = 0 := (colors2 _).resolve_right (forbid2 e75 h54 h2)
      have h92 : f 18 = 1 := (colors2 _).resolve_left (forbid1 e17 h0 h90)
      have h93 : f 66 = 1 := (colors2 _).resolve_left (forbid2 e19 h0 h90)
      have h94 : f 51 = 1 := (colors2 _).resolve_left (forbid1 e22 h0 h91)
      have h95 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e39 h54 h92)
      have h96 : f 114 = 0 := (colors2 _).resolve_right (forbid2 e87 h92 h93)
      have h97 : f 10 = 1 := (colors2 _).resolve_left (forbid2 e11 h0 h95)
      have h98 : f 62 = 1 := (colors2 _).resolve_left (forbid2 e43 h95 h90)
      have h101 : f 92 = 0 := (colors2 _).resolve_right (forbid2 e69 h97 h94)
      have h105 : f 70 = 0 := (colors2 _).resolve_right (forbid2 e141 h98 h93)
      exact e156 ⟨h105.trans h101.symm, h101.trans h96.symm⟩

theorem chromatic114 : Exact support114 3 :=
  exact_succ (k := 2) upper114 lower114
theorem first_class_size114 : (support114.filter (fun x => coloring114 x = 0)).card = 24 := by decide

#print axioms chromatic114
#print axioms first_class_size114

def support115 : Finset ℕ := ([2, 3, 6, 7, 8, 10, 11, 13, 17, 19, 20, 22, 23, 28, 30, 31, 32, 35, 36, 46, 48, 52, 54, 55, 57, 58, 63, 65, 66, 67, 70, 71, 81, 83, 87, 89, 90, 92, 93, 98, 100, 101, 102, 105, 106, 107, 111, 112, 113, 115] : List ℕ).toFinset

def coloring115 (x : ℕ) : Fin 3 :=
  if (0xb0640048a00c48001000180c0058c : ℕ).testBit x then 0 else
  if (0x88003200000006100010400a2040 : ℕ).testBit x then 1 else 2

theorem upper115 : Colorable support115 3 :=
  Or.inr ⟨coloring115, by decide⟩

theorem lower115 : ¬ Colorable support115 2 := by
  apply noTwo_of_fixed 3 (by decide)
  intro f hf h0
  have e11 : ¬ (f 3 = f 7 ∧ f 7 = f 11) :=
    hf 3 (by decide) 7 (by decide) (by decide) (by decide)
  have e12 : ¬ (f 3 = f 8 ∧ f 8 = f 13) :=
    hf 3 (by decide) 8 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 3 = f 13 ∧ f 13 = f 23) :=
    hf 3 (by decide) 13 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 3 = f 17 ∧ f 17 = f 31) :=
    hf 3 (by decide) 17 (by decide) (by decide) (by decide)
  have e17 : ¬ (f 3 = f 19 ∧ f 19 = f 35) :=
    hf 3 (by decide) 19 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 3 = f 30 ∧ f 30 = f 57) :=
    hf 3 (by decide) 30 (by decide) (by decide) (by decide)
  have e19 : ¬ (f 3 = f 35 ∧ f 35 = f 67) :=
    hf 3 (by decide) 35 (by decide) (by decide) (by decide)
  have e22 : ¬ (f 3 = f 52 ∧ f 52 = f 101) :=
    hf 3 (by decide) 52 (by decide) (by decide) (by decide)
  have e25 : ¬ (f 3 = f 57 ∧ f 57 = f 111) :=
    hf 3 (by decide) 57 (by decide) (by decide) (by decide)
  have e27 : ¬ (f 6 = f 7 ∧ f 7 = f 8) :=
    hf 6 (by decide) 7 (by decide) (by decide) (by decide)
  have e28 : ¬ (f 6 = f 8 ∧ f 8 = f 10) :=
    hf 6 (by decide) 8 (by decide) (by decide) (by decide)
  have e29 : ¬ (f 6 = f 13 ∧ f 13 = f 20) :=
    hf 6 (by decide) 13 (by decide) (by decide) (by decide)
  have e30 : ¬ (f 6 = f 17 ∧ f 17 = f 28) :=
    hf 6 (by decide) 17 (by decide) (by decide) (by decide)
  have e31 : ¬ (f 6 = f 19 ∧ f 19 = f 32) :=
    hf 6 (by decide) 19 (by decide) (by decide) (by decide)
  have e38 : ¬ (f 7 = f 10 ∧ f 10 = f 13) :=
    hf 7 (by decide) 10 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 7 = f 13 ∧ f 13 = f 19) :=
    hf 7 (by decide) 13 (by decide) (by decide) (by decide)
  have e40 : ¬ (f 7 = f 19 ∧ f 19 = f 31) :=
    hf 7 (by decide) 19 (by decide) (by decide) (by decide)
  have e42 : ¬ (f 7 = f 32 ∧ f 32 = f 57) :=
    hf 7 (by decide) 32 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 7 = f 35 ∧ f 35 = f 63) :=
    hf 7 (by decide) 35 (by decide) (by decide) (by decide)
  have e47 : ¬ (f 7 = f 57 ∧ f 57 = f 107) :=
    hf 7 (by decide) 57 (by decide) (by decide) (by decide)
  have e48 : ¬ (f 8 = f 19 ∧ f 19 = f 30) :=
    hf 8 (by decide) 19 (by decide) (by decide) (by decide)
  have e57 : ¬ (f 10 = f 19 ∧ f 19 = f 28) :=
    hf 10 (by decide) 19 (by decide) (by decide) (by decide)
  have e66 : ¬ (f 11 = f 17 ∧ f 17 = f 23) :=
    hf 11 (by decide) 17 (by decide) (by decide) (by decide)
  have e69 : ¬ (f 11 = f 52 ∧ f 52 = f 93) :=
    hf 11 (by decide) 52 (by decide) (by decide) (by decide)
  have e73 : ¬ (f 13 = f 35 ∧ f 35 = f 57) :=
    hf 13 (by decide) 35 (by decide) (by decide) (by decide)
  have e75 : ¬ (f 13 = f 57 ∧ f 57 = f 101) :=
    hf 13 (by decide) 57 (by decide) (by decide) (by decide)
  have e77 : ¬ (f 17 = f 20 ∧ f 20 = f 23) :=
    hf 17 (by decide) 20 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 19 = f 63 ∧ f 63 = f 107) :=
    hf 19 (by decide) 63 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 19 = f 67 ∧ f 67 = f 115) :=
    hf 19 (by decide) 67 (by decide) (by decide) (by decide)
  have e123 : ¬ (f 35 = f 71 ∧ f 71 = f 107) :=
    hf 35 (by decide) 71 (by decide) (by decide) (by decide)
  have e141 : ¬ (f 63 = f 67 ∧ f 67 = f 71) :=
    hf 63 (by decide) 67 (by decide) (by decide) (by decide)
  have e151 : ¬ (f 67 = f 89 ∧ f 89 = f 111) :=
    hf 67 (by decide) 89 (by decide) (by decide) (by decide)
  have e156 : ¬ (f 71 = f 93 ∧ f 93 = f 115) :=
    hf 71 (by decide) 93 (by decide) (by decide) (by decide)
  have e168 : ¬ (f 89 = f 102 ∧ f 102 = f 115) :=
    hf 89 (by decide) 102 (by decide) (by decide) (by decide)
  have e173 : ¬ (f 93 = f 102 ∧ f 102 = f 111) :=
    hf 93 (by decide) 102 (by decide) (by decide) (by decide)
  have e183 : ¬ (f 107 = f 111 ∧ f 111 = f 115) :=
    hf 107 (by decide) 111 (by decide) (by decide) (by decide)
  rcases colors2 (f 57) with h1 | h2
  ·
    have h3 : f 30 = 1 := (colors2 _).resolve_left (forbid1 e18 h0 h1)
    have h4 : f 111 = 1 := (colors2 _).resolve_left (forbid2 e25 h0 h1)
    rcases colors2 (f 19) with h5 | h6
    ·
      have h8 : f 35 = 1 := (colors2 _).resolve_left (forbid2 e17 h0 h5)
      rcases colors2 (f 107) with h11 | h12
      ·
        have h14 : f 7 = 1 := (colors2 _).resolve_left (forbid0 e47 h1 h11)
        have h15 : f 63 = 1 := (colors2 _).resolve_left (forbid1 e84 h5 h11)
        exact e43 ⟨h14.trans h8.symm, h8.trans h15.symm⟩
      ·
        have h21 : f 71 = 0 := (colors2 _).resolve_right (forbid1 e123 h8 h12)
        have h22 : f 115 = 0 := (colors2 _).resolve_right (forbid2 e183 h12 h4)
        have h23 : f 93 = 1 := (colors2 _).resolve_left (forbid1 e156 h21 h22)
        have h24 : f 67 = 1 := (colors2 _).resolve_left (forbid1 e87 h5 h22)
        have h27 : f 102 = 0 := (colors2 _).resolve_right (forbid1 e173 h23 h4)
        have h29 : f 89 = 0 := (colors2 _).resolve_right (forbid1 e151 h24 h4)
        exact e168 ⟨h29.trans h27.symm, h27.trans h22.symm⟩
    ·
      have h37 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e48 h6 h3)
      have h39 : f 13 = 1 := (colors2 _).resolve_left (forbid2 e12 h0 h37)
      have h41 : f 7 = 0 := (colors2 _).resolve_right (forbid0 e39 h39 h6)
      have h44 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e27 h41 h37)
      have h45 : f 32 = 1 := (colors2 _).resolve_left (forbid1 e42 h41 h1)
      exact e31 ⟨h44.trans h6.symm, h6.trans h45.symm⟩
  ·
    rcases colors2 (f 13) with h53 | h54
    ·
      have h55 : f 8 = 1 := (colors2 _).resolve_left (forbid1 e12 h0 h53)
      have h56 : f 23 = 1 := (colors2 _).resolve_left (forbid2 e15 h0 h53)
      rcases colors2 (f 7) with h58 | h59
      ·
        have h60 : f 11 = 1 := (colors2 _).resolve_left (forbid2 e11 h0 h58)
        have h61 : f 10 = 1 := (colors2 _).resolve_left (forbid1 e38 h58 h53)
        have h62 : f 19 = 1 := (colors2 _).resolve_left (forbid2 e39 h58 h53)
        have h63 : f 17 = 0 := (colors2 _).resolve_right (forbid1 e66 h60 h56)
        have h65 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e28 h55 h61)
        have h66 : f 28 = 0 := (colors2 _).resolve_right (forbid2 e57 h61 h62)
        exact e30 ⟨h65.trans h63.symm, h63.trans h66.symm⟩
      ·
        have h70 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e27 h59 h55)
        have h71 : f 32 = 0 := (colors2 _).resolve_right (forbid1 e42 h59 h2)
        have h73 : f 20 = 1 := (colors2 _).resolve_left (forbid2 e29 h70 h53)
        have h74 : f 19 = 1 := (colors2 _).resolve_left (forbid1 e31 h70 h71)
        have h78 : f 17 = 0 := (colors2 _).resolve_right (forbid0 e77 h73 h56)
        have h80 : f 31 = 0 := (colors2 _).resolve_right (forbid2 e40 h59 h74)
        exact e16 ⟨h0.trans h78.symm, h78.trans h80.symm⟩
    ·
      have h90 : f 35 = 0 := (colors2 _).resolve_right (forbid1 e73 h54 h2)
      have h91 : f 101 = 0 := (colors2 _).resolve_right (forbid2 e75 h54 h2)
      have h92 : f 19 = 1 := (colors2 _).resolve_left (forbid1 e17 h0 h90)
      have h93 : f 67 = 1 := (colors2 _).resolve_left (forbid2 e19 h0 h90)
      have h94 : f 52 = 1 := (colors2 _).resolve_left (forbid1 e22 h0 h91)
      have h95 : f 7 = 0 := (colors2 _).resolve_right (forbid0 e39 h54 h92)
      have h96 : f 115 = 0 := (colors2 _).resolve_right (forbid2 e87 h92 h93)
      have h97 : f 11 = 1 := (colors2 _).resolve_left (forbid2 e11 h0 h95)
      have h98 : f 63 = 1 := (colors2 _).resolve_left (forbid2 e43 h95 h90)
      have h101 : f 93 = 0 := (colors2 _).resolve_right (forbid2 e69 h97 h94)
      have h105 : f 71 = 0 := (colors2 _).resolve_right (forbid2 e141 h98 h93)
      exact e156 ⟨h105.trans h101.symm, h101.trans h96.symm⟩

theorem chromatic115 : Exact support115 3 :=
  exact_succ (k := 2) upper115 lower115
theorem first_class_size115 : (support115.filter (fun x => coloring115 x = 0)).card = 24 := by decide

#print axioms chromatic115
#print axioms first_class_size115

def support116 : Finset ℕ := ([1, 3, 4, 5, 8, 9, 10, 14, 15, 16, 18, 23, 24, 26, 27, 29, 33, 35, 45, 46, 49, 50, 51, 53, 58, 59, 61, 62, 64, 68, 70, 80, 81, 84, 85, 86, 88, 93, 94, 95, 97, 103, 105, 106, 108, 109, 110, 113, 114, 116] : List ℕ).toFinset

def coloring116 (x : ℕ) : Fin 3 :=
  if (0x163402601000100404600a2404c220 : ℕ).testBit x then 0 else
  if (0x4200800200014820000009010408 : ℕ).testBit x then 1 else 2

theorem upper116 : Colorable support116 3 :=
  Or.inr ⟨coloring116, by decide⟩

theorem lower116 : ¬ Colorable support116 2 := by
  apply noTwo_of_fixed 59 (by decide)
  intro f hf h0
  have e1 : ¬ (f 1 = f 5 ∧ f 5 = f 9) :=
    hf 1 (by decide) 5 (by decide) (by decide) (by decide)
  have e9 : ¬ (f 1 = f 49 ∧ f 49 = f 97) :=
    hf 1 (by decide) 49 (by decide) (by decide) (by decide)
  have e33 : ¬ (f 5 = f 10 ∧ f 10 = f 15) :=
    hf 5 (by decide) 10 (by decide) (by decide) (by decide)
  have e40 : ¬ (f 5 = f 49 ∧ f 49 = f 93) :=
    hf 5 (by decide) 49 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 5 = f 59 ∧ f 59 = f 113) :=
    hf 5 (by decide) 59 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 9 = f 45 ∧ f 45 = f 81) :=
    hf 9 (by decide) 45 (by decide) (by decide) (by decide)
  have e63 : ¬ (f 9 = f 53 ∧ f 53 = f 97) :=
    hf 9 (by decide) 53 (by decide) (by decide) (by decide)
  have e64 : ¬ (f 9 = f 59 ∧ f 59 = f 109) :=
    hf 9 (by decide) 59 (by decide) (by decide) (by decide)
  have e71 : ¬ (f 10 = f 59 ∧ f 59 = f 108) :=
    hf 10 (by decide) 59 (by decide) (by decide) (by decide)
  have e85 : ¬ (f 15 = f 62 ∧ f 62 = f 109) :=
    hf 15 (by decide) 62 (by decide) (by decide) (by decide)
  have e122 : ¬ (f 35 = f 58 ∧ f 58 = f 81) :=
    hf 35 (by decide) 58 (by decide) (by decide) (by decide)
  have e123 : ¬ (f 35 = f 64 ∧ f 64 = f 93) :=
    hf 35 (by decide) 64 (by decide) (by decide) (by decide)
  have e124 : ¬ (f 35 = f 70 ∧ f 70 = f 105) :=
    hf 35 (by decide) 70 (by decide) (by decide) (by decide)
  have e125 : ¬ (f 45 = f 49 ∧ f 49 = f 53) :=
    hf 45 (by decide) 49 (by decide) (by decide) (by decide)
  have e134 : ¬ (f 49 = f 81 ∧ f 81 = f 113) :=
    hf 49 (by decide) 81 (by decide) (by decide) (by decide)
  have e140 : ¬ (f 53 = f 81 ∧ f 81 = f 109) :=
    hf 53 (by decide) 81 (by decide) (by decide) (by decide)
  have e142 : ¬ (f 58 = f 64 ∧ f 64 = f 70) :=
    hf 58 (by decide) 64 (by decide) (by decide) (by decide)
  have e145 : ¬ (f 59 = f 70 ∧ f 70 = f 81) :=
    hf 59 (by decide) 70 (by decide) (by decide) (by decide)
  have e146 : ¬ (f 59 = f 81 ∧ f 81 = f 103) :=
    hf 59 (by decide) 81 (by decide) (by decide) (by decide)
  have e148 : ¬ (f 59 = f 86 ∧ f 86 = f 113) :=
    hf 59 (by decide) 86 (by decide) (by decide) (by decide)
  have e152 : ¬ (f 62 = f 86 ∧ f 86 = f 110) :=
    hf 62 (by decide) 86 (by decide) (by decide) (by decide)
  have e166 : ¬ (f 81 = f 93 ∧ f 93 = f 105) :=
    hf 81 (by decide) 93 (by decide) (by decide) (by decide)
  have e167 : ¬ (f 81 = f 95 ∧ f 95 = f 109) :=
    hf 81 (by decide) 95 (by decide) (by decide) (by decide)
  have e168 : ¬ (f 81 = f 97 ∧ f 97 = f 113) :=
    hf 81 (by decide) 97 (by decide) (by decide) (by decide)
  have e174 : ¬ (f 85 = f 95 ∧ f 95 = f 105) :=
    hf 85 (by decide) 95 (by decide) (by decide) (by decide)
  have e175 : ¬ (f 85 = f 97 ∧ f 97 = f 109) :=
    hf 85 (by decide) 97 (by decide) (by decide) (by decide)
  have e176 : ¬ (f 86 = f 97 ∧ f 97 = f 108) :=
    hf 86 (by decide) 97 (by decide) (by decide) (by decide)
  have e179 : ¬ (f 93 = f 95 ∧ f 95 = f 97) :=
    hf 93 (by decide) 95 (by decide) (by decide) (by decide)
  have e180 : ¬ (f 93 = f 103 ∧ f 103 = f 113) :=
    hf 93 (by decide) 103 (by decide) (by decide) (by decide)
  have e182 : ¬ (f 97 = f 103 ∧ f 103 = f 109) :=
    hf 97 (by decide) 103 (by decide) (by decide) (by decide)
  have e183 : ¬ (f 97 = f 105 ∧ f 105 = f 113) :=
    hf 97 (by decide) 105 (by decide) (by decide) (by decide)
  have e185 : ¬ (f 103 = f 108 ∧ f 108 = f 113) :=
    hf 103 (by decide) 108 (by decide) (by decide) (by decide)
  have e189 : ¬ (f 108 = f 109 ∧ f 109 = f 110) :=
    hf 108 (by decide) 109 (by decide) (by decide) (by decide)
  rcases colors2 (f 113) with h1 | h2
  ·
    have h3 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e43 h0 h1)
    have h4 : f 86 = 1 := (colors2 _).resolve_left (forbid1 e148 h0 h1)
    rcases colors2 (f 97) with h5 | h6
    ·
      have h7 : f 81 = 1 := (colors2 _).resolve_left (forbid0 e168 h5 h1)
      have h8 : f 105 = 1 := (colors2 _).resolve_left (forbid1 e183 h5 h1)
      have h9 : f 93 = 0 := (colors2 _).resolve_right (forbid1 e166 h7 h8)
      have h10 : f 95 = 1 := (colors2 _).resolve_left (forbid1 e179 h9 h5)
      have h14 : f 109 = 0 := (colors2 _).resolve_right (forbid2 e167 h7 h10)
      have h15 : f 85 = 0 := (colors2 _).resolve_right (forbid0 e174 h10 h8)
      exact e175 ⟨h15.trans h5.symm, h5.trans h14.symm⟩
    ·
      have h24 : f 108 = 0 := (colors2 _).resolve_right (forbid2 e176 h4 h6)
      have h25 : f 10 = 1 := (colors2 _).resolve_left (forbid0 e71 h0 h24)
      have h26 : f 103 = 1 := (colors2 _).resolve_left (forbid0 e185 h24 h1)
      have h27 : f 15 = 0 := (colors2 _).resolve_right (forbid2 e33 h3 h25)
      have h28 : f 109 = 0 := (colors2 _).resolve_right (forbid2 e182 h6 h26)
      have h30 : f 62 = 1 := (colors2 _).resolve_left (forbid1 e85 h27 h28)
      have h36 : f 110 = 1 := (colors2 _).resolve_left (forbid2 e189 h24 h28)
      exact e152 ⟨h30.trans h4.symm, h4.trans h36.symm⟩
  ·
    rcases colors2 (f 81) with h45 | h46
    ·
      have h47 : f 70 = 1 := (colors2 _).resolve_left (forbid1 e145 h0 h45)
      have h48 : f 103 = 1 := (colors2 _).resolve_left (forbid2 e146 h0 h45)
      have h50 : f 93 = 0 := (colors2 _).resolve_right (forbid0 e180 h48 h2)
      have h52 : f 105 = 1 := (colors2 _).resolve_left (forbid2 e166 h45 h50)
      have h54 : f 35 = 0 := (colors2 _).resolve_right (forbid0 e124 h47 h52)
      have h57 : f 58 = 1 := (colors2 _).resolve_left (forbid1 e122 h54 h45)
      have h58 : f 64 = 1 := (colors2 _).resolve_left (forbid1 e123 h54 h50)
      exact e142 ⟨h57.trans h58.symm, h58.trans h47.symm⟩
    ·
      have h72 : f 49 = 0 := (colors2 _).resolve_right (forbid0 e134 h46 h2)
      have h73 : f 97 = 0 := (colors2 _).resolve_right (forbid1 e168 h46 h2)
      have h74 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e9 h72 h73)
      rcases colors2 (f 109) with h75 | h76
      ·
        have h77 : f 9 = 1 := (colors2 _).resolve_left (forbid0 e64 h0 h75)
        have h80 : f 103 = 1 := (colors2 _).resolve_left (forbid1 e182 h73 h75)
        have h81 : f 5 = 0 := (colors2 _).resolve_right (forbid1 e1 h74 h77)
        have h86 : f 93 = 0 := (colors2 _).resolve_right (forbid0 e180 h80 h2)
        exact e40 ⟨h81.trans h72.symm, h72.trans h86.symm⟩
      ·
        have h90 : f 53 = 0 := (colors2 _).resolve_right (forbid0 e140 h46 h76)
        have h93 : f 9 = 1 := (colors2 _).resolve_left (forbid0 e63 h90 h73)
        have h94 : f 45 = 1 := (colors2 _).resolve_left (forbid0 e125 h72 h90)
        exact e61 ⟨h93.trans h94.symm, h94.trans h46.symm⟩

theorem chromatic116 : Exact support116 3 :=
  exact_succ (k := 2) upper116 lower116
theorem first_class_size116 : (support116.filter (fun x => coloring116 x = 0)).card = 24 := by decide

#print axioms chromatic116
#print axioms first_class_size116

def support117 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 14, 15, 17, 18, 19, 23, 26, 28, 29, 30, 36, 37, 40, 45, 47, 50, 52, 56, 58, 59, 61, 62, 63, 70, 73, 85, 89, 91, 92, 94, 95, 96, 100, 102, 103, 105, 106, 107, 111, 113, 114, 116, 117] : List ℕ).toFinset

def coloring117 (x : ℕ) : Fin 3 :=
  if (0x328850d02000000100a1103408c148 : ℕ).testBit x then 0 else
  if (0x4068008000200a010002040040224 : ℕ).testBit x then 1 else 2

theorem upper117 : Colorable support117 3 :=
  Or.inr ⟨coloring117, by decide⟩

theorem lower117 : ¬ Colorable support117 2 := by
  apply noTwo_of_fixed 61 (by decide)
  intro f hf h0
  have e2 : ¬ (f 1 = f 5 ∧ f 5 = f 9) :=
    hf 1 (by decide) 5 (by decide) (by decide) (by decide)
  have e4 : ¬ (f 1 = f 9 ∧ f 9 = f 17) :=
    hf 1 (by decide) 9 (by decide) (by decide) (by decide)
  have e5 : ¬ (f 1 = f 15 ∧ f 15 = f 29) :=
    hf 1 (by decide) 15 (by decide) (by decide) (by decide)
  have e13 : ¬ (f 1 = f 59 ∧ f 59 = f 117) :=
    hf 1 (by decide) 59 (by decide) (by decide) (by decide)
  have e32 : ¬ (f 5 = f 17 ∧ f 17 = f 29) :=
    hf 5 (by decide) 17 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 5 = f 59 ∧ f 59 = f 113) :=
    hf 5 (by decide) 59 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 9 = f 19 ∧ f 19 = f 29) :=
    hf 9 (by decide) 19 (by decide) (by decide) (by decide)
  have e68 : ¬ (f 9 = f 61 ∧ f 61 = f 113) :=
    hf 9 (by decide) 61 (by decide) (by decide) (by decide)
  have e69 : ¬ (f 9 = f 63 ∧ f 63 = f 117) :=
    hf 9 (by decide) 63 (by decide) (by decide) (by decide)
  have e72 : ¬ (f 15 = f 17 ∧ f 17 = f 19) :=
    hf 15 (by decide) 17 (by decide) (by decide) (by decide)
  have e73 : ¬ (f 15 = f 19 ∧ f 19 = f 23) :=
    hf 15 (by decide) 19 (by decide) (by decide) (by decide)
  have e79 : ¬ (f 15 = f 59 ∧ f 59 = f 103) :=
    hf 15 (by decide) 59 (by decide) (by decide) (by decide)
  have e80 : ¬ (f 15 = f 61 ∧ f 61 = f 107) :=
    hf 15 (by decide) 61 (by decide) (by decide) (by decide)
  have e82 : ¬ (f 17 = f 18 ∧ f 18 = f 19) :=
    hf 17 (by decide) 18 (by decide) (by decide) (by decide)
  have e83 : ¬ (f 17 = f 23 ∧ f 23 = f 29) :=
    hf 17 (by decide) 23 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 17 = f 40 ∧ f 40 = f 63) :=
    hf 17 (by decide) 40 (by decide) (by decide) (by decide)
  have e88 : ¬ (f 17 = f 62 ∧ f 62 = f 107) :=
    hf 17 (by decide) 62 (by decide) (by decide) (by decide)
  have e90 : ¬ (f 18 = f 29 ∧ f 29 = f 40) :=
    hf 18 (by decide) 29 (by decide) (by decide) (by decide)
  have e97 : ¬ (f 19 = f 40 ∧ f 40 = f 61) :=
    hf 19 (by decide) 40 (by decide) (by decide) (by decide)
  have e99 : ¬ (f 19 = f 61 ∧ f 61 = f 103) :=
    hf 19 (by decide) 61 (by decide) (by decide) (by decide)
  have e101 : ¬ (f 19 = f 63 ∧ f 63 = f 107) :=
    hf 19 (by decide) 63 (by decide) (by decide) (by decide)
  have e106 : ¬ (f 23 = f 63 ∧ f 63 = f 103) :=
    hf 23 (by decide) 63 (by decide) (by decide) (by decide)
  have e148 : ¬ (f 59 = f 61 ∧ f 61 = f 63) :=
    hf 59 (by decide) 61 (by decide) (by decide) (by decide)
  have e150 : ¬ (f 61 = f 62 ∧ f 62 = f 63) :=
    hf 61 (by decide) 62 (by decide) (by decide) (by decide)
  rcases colors2 (f 19) with h1 | h2
  ·
    have h3 : f 40 = 1 := (colors2 _).resolve_left (forbid1 e97 h1 h0)
    have h4 : f 103 = 1 := (colors2 _).resolve_left (forbid2 e99 h1 h0)
    rcases colors2 (f 63) with h5 | h6
    ·
      have h7 : f 107 = 1 := (colors2 _).resolve_left (forbid2 e101 h1 h5)
      have h8 : f 59 = 1 := (colors2 _).resolve_left (forbid0 e148 h0 h5)
      have h9 : f 62 = 1 := (colors2 _).resolve_left (forbid1 e150 h0 h5)
      have h10 : f 17 = 0 := (colors2 _).resolve_right (forbid0 e88 h9 h7)
      have h13 : f 15 = 0 := (colors2 _).resolve_right (forbid0 e79 h8 h4)
      exact e72 ⟨h13.trans h10.symm, h10.trans h1.symm⟩
    ·
      have h16 : f 17 = 0 := (colors2 _).resolve_right (forbid0 e84 h3 h6)
      have h17 : f 23 = 0 := (colors2 _).resolve_right (forbid0 e106 h6 h4)
      have h19 : f 18 = 1 := (colors2 _).resolve_left (forbid1 e82 h16 h1)
      have h20 : f 29 = 1 := (colors2 _).resolve_left (forbid2 e83 h16 h17)
      exact e90 ⟨h19.trans h20.symm, h20.trans h3.symm⟩
  ·
    rcases colors2 (f 9) with h25 | h26
    ·
      have h27 : f 113 = 1 := (colors2 _).resolve_left (forbid2 e68 h25 h0)
      rcases colors2 (f 63) with h28 | h29
      ·
        have h31 : f 117 = 1 := (colors2 _).resolve_left (forbid2 e69 h25 h28)
        have h32 : f 59 = 1 := (colors2 _).resolve_left (forbid0 e148 h0 h28)
        have h35 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e13 h32 h31)
        have h36 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e39 h32 h27)
        exact e2 ⟨h35.trans h36.symm, h36.trans h25.symm⟩
      ·
        have h42 : f 107 = 0 := (colors2 _).resolve_right (forbid2 e101 h2 h29)
        have h44 : f 15 = 1 := (colors2 _).resolve_left (forbid0 e80 h0 h42)
        have h46 : f 17 = 0 := (colors2 _).resolve_right (forbid1 e72 h44 h2)
        have h47 : f 23 = 0 := (colors2 _).resolve_right (forbid2 e73 h44 h2)
        have h50 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e4 h25 h46)
        have h51 : f 29 = 1 := (colors2 _).resolve_left (forbid2 e83 h46 h47)
        exact e5 ⟨h50.trans h44.symm, h44.trans h51.symm⟩
    ·
      have h59 : f 29 = 0 := (colors2 _).resolve_right (forbid2 e59 h26 h2)
      rcases colors2 (f 17) with h61 | h62
      ·
        have h63 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e32 h61 h59)
        have h64 : f 23 = 1 := (colors2 _).resolve_left (forbid1 e83 h61 h59)
        have h66 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e2 h63 h26)
        have h69 : f 15 = 0 := (colors2 _).resolve_right (forbid0 e73 h2 h64)
        exact e5 ⟨h66.trans h69.symm, h69.trans h59.symm⟩
      ·
        have h72 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e4 h26 h62)
        have h73 : f 15 = 0 := (colors2 _).resolve_right (forbid0 e72 h62 h2)
        exact e5 ⟨h72.trans h73.symm, h73.trans h59.symm⟩

theorem chromatic117 : Exact support117 3 :=
  exact_succ (k := 2) upper117 lower117
theorem first_class_size117 : (support117.filter (fun x => coloring117 x = 0)).card = 25 := by decide

#print axioms chromatic117
#print axioms first_class_size117

def support118 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 16, 18, 19, 24, 27, 29, 30, 31, 45, 48, 49, 51, 52, 55, 56, 57, 61, 62, 64, 65, 68, 70, 78, 88, 89, 90, 92, 93, 97, 99, 100, 102, 103, 104, 109, 110, 112, 113, 116, 117, 118] : List ℕ).toFinset

def coloring118 (x : ℕ) : Fin 3 :=
  if (0x63411a30000042401220000009850c : ℕ).testBit x then 0 else
  if (0x1020000500000003090000c8040002 : ℕ).testBit x then 1 else 2

theorem upper118 : Colorable support118 3 :=
  Or.inr ⟨coloring118, by decide⟩

theorem lower118 : ¬ Colorable support118 2 := by
  apply noTwo_of_fixed 52 (by decide)
  intro f hf h0
  have e2 : ¬ (f 1 = f 5 ∧ f 5 = f 9) :=
    hf 1 (by decide) 5 (by decide) (by decide) (by decide)
  have e3 : ¬ (f 1 = f 8 ∧ f 8 = f 15) :=
    hf 1 (by decide) 8 (by decide) (by decide) (by decide)
  have e9 : ¬ (f 1 = f 45 ∧ f 45 = f 89) :=
    hf 1 (by decide) 45 (by decide) (by decide) (by decide)
  have e14 : ¬ (f 2 = f 5 ∧ f 5 = f 8) :=
    hf 2 (by decide) 5 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 2 = f 6 ∧ f 6 = f 10) :=
    hf 2 (by decide) 6 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 2 = f 9 ∧ f 9 = f 16) :=
    hf 2 (by decide) 9 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 2 = f 16 ∧ f 16 = f 30) :=
    hf 2 (by decide) 16 (by decide) (by decide) (by decide)
  have e19 : ¬ (f 2 = f 27 ∧ f 27 = f 52) :=
    hf 2 (by decide) 27 (by decide) (by decide) (by decide)
  have e20 : ¬ (f 2 = f 29 ∧ f 29 = f 56) :=
    hf 2 (by decide) 29 (by decide) (by decide) (by decide)
  have e21 : ¬ (f 2 = f 45 ∧ f 45 = f 88) :=
    hf 2 (by decide) 45 (by decide) (by decide) (by decide)
  have e22 : ¬ (f 2 = f 51 ∧ f 51 = f 100) :=
    hf 2 (by decide) 51 (by decide) (by decide) (by decide)
  have e23 : ¬ (f 2 = f 52 ∧ f 52 = f 102) :=
    hf 2 (by decide) 52 (by decide) (by decide) (by decide)
  have e38 : ¬ (f 5 = f 16 ∧ f 16 = f 27) :=
    hf 5 (by decide) 16 (by decide) (by decide) (by decide)
  have e51 : ¬ (f 6 = f 27 ∧ f 27 = f 48) :=
    hf 6 (by decide) 27 (by decide) (by decide) (by decide)
  have e52 : ¬ (f 6 = f 29 ∧ f 29 = f 52) :=
    hf 6 (by decide) 29 (by decide) (by decide) (by decide)
  have e53 : ¬ (f 6 = f 31 ∧ f 31 = f 56) :=
    hf 6 (by decide) 31 (by decide) (by decide) (by decide)
  have e60 : ¬ (f 8 = f 16 ∧ f 16 = f 24) :=
    hf 8 (by decide) 16 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 8 = f 30 ∧ f 30 = f 52) :=
    hf 8 (by decide) 30 (by decide) (by decide) (by decide)
  have e70 : ¬ (f 9 = f 27 ∧ f 27 = f 45) :=
    hf 9 (by decide) 27 (by decide) (by decide) (by decide)
  have e72 : ¬ (f 9 = f 30 ∧ f 30 = f 51) :=
    hf 9 (by decide) 30 (by decide) (by decide) (by decide)
  have e77 : ¬ (f 10 = f 29 ∧ f 29 = f 48) :=
    hf 10 (by decide) 29 (by decide) (by decide) (by decide)
  have e78 : ¬ (f 10 = f 31 ∧ f 31 = f 52) :=
    hf 10 (by decide) 31 (by decide) (by decide) (by decide)
  have e82 : ¬ (f 10 = f 56 ∧ f 56 = f 102) :=
    hf 10 (by decide) 56 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 15 = f 52 ∧ f 52 = f 89) :=
    hf 15 (by decide) 52 (by decide) (by decide) (by decide)
  have e92 : ¬ (f 16 = f 52 ∧ f 52 = f 88) :=
    hf 16 (by decide) 52 (by decide) (by decide) (by decide)
  have e110 : ¬ (f 24 = f 62 ∧ f 62 = f 100) :=
    hf 24 (by decide) 62 (by decide) (by decide) (by decide)
  have e134 : ¬ (f 45 = f 55 ∧ f 55 = f 65) :=
    hf 45 (by decide) 55 (by decide) (by decide) (by decide)
  have e135 : ¬ (f 48 = f 52 ∧ f 52 = f 56) :=
    hf 48 (by decide) 52 (by decide) (by decide) (by decide)
  have e136 : ¬ (f 48 = f 55 ∧ f 55 = f 62) :=
    hf 48 (by decide) 55 (by decide) (by decide) (by decide)
  have e138 : ¬ (f 48 = f 68 ∧ f 68 = f 88) :=
    hf 48 (by decide) 68 (by decide) (by decide) (by decide)
  have e140 : ¬ (f 49 = f 52 ∧ f 52 = f 55) :=
    hf 49 (by decide) 52 (by decide) (by decide) (by decide)
  have e142 : ¬ (f 49 = f 57 ∧ f 57 = f 65) :=
    hf 49 (by decide) 57 (by decide) (by decide) (by decide)
  have e144 : ¬ (f 51 = f 70 ∧ f 70 = f 89) :=
    hf 51 (by decide) 70 (by decide) (by decide) (by decide)
  have e148 : ¬ (f 52 = f 70 ∧ f 70 = f 88) :=
    hf 52 (by decide) 70 (by decide) (by decide) (by decide)
  have e150 : ¬ (f 55 = f 56 ∧ f 56 = f 57) :=
    hf 55 (by decide) 56 (by decide) (by decide) (by decide)
  have e151 : ¬ (f 56 = f 62 ∧ f 62 = f 68) :=
    hf 56 (by decide) 62 (by decide) (by decide) (by decide)
  have e157 : ¬ (f 62 = f 70 ∧ f 70 = f 78) :=
    hf 62 (by decide) 70 (by decide) (by decide) (by decide)
  have e171 : ¬ (f 78 = f 89 ∧ f 89 = f 100) :=
    hf 78 (by decide) 89 (by decide) (by decide) (by decide)
  rcases colors2 (f 88) with h1 | h2
  ·
    have h3 : f 16 = 1 := (colors2 _).resolve_left (forbid0 e92 h0 h1)
    have h4 : f 70 = 1 := (colors2 _).resolve_left (forbid1 e148 h0 h1)
    rcases colors2 (f 2) with h5 | h6
    ·
      have h7 : f 27 = 1 := (colors2 _).resolve_left (forbid1 e19 h5 h0)
      have h8 : f 45 = 1 := (colors2 _).resolve_left (forbid1 e21 h5 h1)
      have h10 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e38 h3 h7)
      have h11 : f 9 = 0 := (colors2 _).resolve_right (forbid0 e70 h7 h8)
      have h13 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e2 h10 h11)
      have h14 : f 8 = 1 := (colors2 _).resolve_left (forbid2 e14 h5 h10)
      have h17 : f 15 = 0 := (colors2 _).resolve_right (forbid2 e3 h13 h14)
      have h19 : f 89 = 0 := (colors2 _).resolve_right (forbid2 e9 h13 h8)
      exact e87 ⟨h17.trans h0.symm, h0.trans h19.symm⟩
    ·
      have h26 : f 9 = 0 := (colors2 _).resolve_right (forbid1 e16 h6 h3)
      have h27 : f 30 = 0 := (colors2 _).resolve_right (forbid2 e18 h6 h3)
      have h28 : f 51 = 1 := (colors2 _).resolve_left (forbid2 e72 h26 h27)
      have h29 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e62 h27 h0)
      have h30 : f 100 = 0 := (colors2 _).resolve_right (forbid2 e22 h6 h28)
      have h31 : f 89 = 0 := (colors2 _).resolve_right (forbid2 e144 h28 h4)
      have h33 : f 24 = 0 := (colors2 _).resolve_right (forbid2 e60 h29 h3)
      have h34 : f 62 = 1 := (colors2 _).resolve_left (forbid1 e110 h33 h30)
      have h36 : f 78 = 1 := (colors2 _).resolve_left (forbid0 e171 h31 h30)
      exact e157 ⟨h34.trans h4.symm, h4.trans h36.symm⟩
  ·
    rcases colors2 (f 2) with h52 | h53
    ·
      have h54 : f 27 = 1 := (colors2 _).resolve_left (forbid1 e19 h52 h0)
      have h55 : f 102 = 1 := (colors2 _).resolve_left (forbid2 e23 h52 h0)
      rcases colors2 (f 56) with h57 | h58
      ·
        have h59 : f 29 = 1 := (colors2 _).resolve_left (forbid1 e20 h52 h57)
        have h61 : f 48 = 1 := (colors2 _).resolve_left (forbid0 e135 h0 h57)
        have h62 : f 10 = 0 := (colors2 _).resolve_right (forbid0 e77 h59 h61)
        have h66 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e51 h54 h61)
        exact e15 ⟨h52.trans h66.symm, h66.trans h62.symm⟩
      ·
        have h69 : f 10 = 0 := (colors2 _).resolve_right (forbid0 e82 h58 h55)
        have h71 : f 6 = 1 := (colors2 _).resolve_left (forbid1 e15 h52 h69)
        have h73 : f 31 = 1 := (colors2 _).resolve_left (forbid1 e78 h69 h0)
        exact e53 ⟨h71.trans h73.symm, h73.trans h58.symm⟩
    ·
      have h77 : f 45 = 0 := (colors2 _).resolve_right (forbid1 e21 h53 h2)
      rcases colors2 (f 56) with h78 | h79
      ·
        have h80 : f 48 = 1 := (colors2 _).resolve_left (forbid0 e135 h0 h78)
        have h82 : f 68 = 0 := (colors2 _).resolve_right (forbid1 e138 h80 h2)
        have h85 : f 62 = 1 := (colors2 _).resolve_left (forbid1 e151 h78 h82)
        have h87 : f 55 = 0 := (colors2 _).resolve_right (forbid1 e136 h80 h85)
        have h90 : f 65 = 1 := (colors2 _).resolve_left (forbid2 e134 h77 h87)
        have h91 : f 49 = 1 := (colors2 _).resolve_left (forbid0 e140 h0 h87)
        have h92 : f 57 = 1 := (colors2 _).resolve_left (forbid2 e150 h87 h78)
        exact e142 ⟨h91.trans h92.symm, h92.trans h90.symm⟩
      ·
        have h101 : f 29 = 0 := (colors2 _).resolve_right (forbid1 e20 h53 h79)
        have h104 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e52 h101 h0)
        have h108 : f 10 = 0 := (colors2 _).resolve_right (forbid2 e15 h53 h104)
        have h110 : f 31 = 0 := (colors2 _).resolve_right (forbid1 e53 h104 h79)
        exact e78 ⟨h108.trans h110.symm, h110.trans h0.symm⟩

theorem chromatic118 : Exact support118 3 :=
  exact_succ (k := 2) upper118 lower118
theorem first_class_size118 : (support118.filter (fun x => coloring118 x = 0)).card = 24 := by decide

#print axioms chromatic118
#print axioms first_class_size118

def support119 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 16, 17, 19, 26, 27, 29, 30, 32, 33, 34, 37, 46, 52, 53, 54, 56, 61, 62, 63, 67, 68, 69, 73, 81, 84, 87, 88, 91, 96, 97, 98, 102, 103, 104, 106, 107, 111, 113, 114, 116, 119] : List ℕ).toFinset

def coloring119 (x : ℕ) : Fin 3 :=
  if (0x8681440012000081304021440b0228 : ℕ).testBit x then 0 else
  if (0xc83000000186000000000000442 : ℕ).testBit x then 1 else 2

theorem upper119 : Colorable support119 3 :=
  Or.inr ⟨coloring119, by decide⟩

theorem lower119 : ¬ Colorable support119 2 := by
  apply noTwo_of_fixed 1 (by decide)
  intro f hf h0
  have e0 : ¬ (f 1 = f 2 ∧ f 2 = f 3) :=
    hf 1 (by decide) 2 (by decide) (by decide) (by decide)
  have e1 : ¬ (f 1 = f 3 ∧ f 3 = f 5) :=
    hf 1 (by decide) 3 (by decide) (by decide) (by decide)
  have e2 : ¬ (f 1 = f 5 ∧ f 5 = f 9) :=
    hf 1 (by decide) 5 (by decide) (by decide) (by decide)
  have e3 : ¬ (f 1 = f 8 ∧ f 8 = f 15) :=
    hf 1 (by decide) 8 (by decide) (by decide) (by decide)
  have e5 : ¬ (f 1 = f 10 ∧ f 10 = f 19) :=
    hf 1 (by decide) 10 (by decide) (by decide) (by decide)
  have e6 : ¬ (f 1 = f 15 ∧ f 15 = f 29) :=
    hf 1 (by decide) 15 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 1 = f 17 ∧ f 17 = f 33) :=
    hf 1 (by decide) 17 (by decide) (by decide) (by decide)
  have e17 : ¬ (f 2 = f 5 ∧ f 5 = f 8) :=
    hf 2 (by decide) 5 (by decide) (by decide) (by decide)
  have e29 : ¬ (f 3 = f 9 ∧ f 9 = f 15) :=
    hf 3 (by decide) 9 (by decide) (by decide) (by decide)
  have e32 : ¬ (f 3 = f 16 ∧ f 16 = f 29) :=
    hf 3 (by decide) 16 (by decide) (by decide) (by decide)
  have e37 : ¬ (f 5 = f 10 ∧ f 10 = f 15) :=
    hf 5 (by decide) 10 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 5 = f 17 ∧ f 17 = f 29) :=
    hf 5 (by decide) 17 (by decide) (by decide) (by decide)
  have e40 : ¬ (f 5 = f 19 ∧ f 19 = f 33) :=
    hf 5 (by decide) 19 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 8 = f 9 ∧ f 9 = f 10) :=
    hf 8 (by decide) 9 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 15 = f 16 ∧ f 16 = f 17) :=
    hf 15 (by decide) 16 (by decide) (by decide) (by decide)
  have e85 : ¬ (f 15 = f 17 ∧ f 17 = f 19) :=
    hf 15 (by decide) 17 (by decide) (by decide) (by decide)
  rcases colors2 (f 5) with h1 | h2
  ·
    have h3 : f 3 = 1 := (colors2 _).resolve_left (forbid1 e1 h0 h1)
    have h4 : f 9 = 1 := (colors2 _).resolve_left (forbid2 e2 h0 h1)
    have h6 : f 15 = 0 := (colors2 _).resolve_right (forbid2 e29 h3 h4)
    have h7 : f 8 = 1 := (colors2 _).resolve_left (forbid1 e3 h0 h6)
    have h9 : f 10 = 1 := (colors2 _).resolve_left (forbid1 e37 h1 h6)
    exact e61 ⟨h7.trans h4.symm, h4.trans h9.symm⟩
  ·
    rcases colors2 (f 15) with h10 | h11
    ·
      have h12 : f 8 = 1 := (colors2 _).resolve_left (forbid1 e3 h0 h10)
      have h13 : f 29 = 1 := (colors2 _).resolve_left (forbid2 e6 h0 h10)
      have h14 : f 2 = 0 := (colors2 _).resolve_right (forbid0 e17 h2 h12)
      have h15 : f 17 = 0 := (colors2 _).resolve_right (forbid1 e39 h2 h13)
      have h17 : f 3 = 1 := (colors2 _).resolve_left (forbid2 e0 h0 h14)
      have h22 : f 16 = 1 := (colors2 _).resolve_left (forbid1 e84 h10 h15)
      exact e32 ⟨h17.trans h22.symm, h22.trans h13.symm⟩
    ·
      have h28 : f 10 = 0 := (colors2 _).resolve_right (forbid1 e37 h2 h11)
      have h29 : f 19 = 1 := (colors2 _).resolve_left (forbid2 e5 h0 h28)
      have h30 : f 33 = 0 := (colors2 _).resolve_right (forbid2 e40 h2 h29)
      have h31 : f 17 = 0 := (colors2 _).resolve_right (forbid1 e85 h11 h29)
      exact e7 ⟨h0.trans h31.symm, h31.trans h30.symm⟩

theorem chromatic119 : Exact support119 3 :=
  exact_succ (k := 2) upper119 lower119
theorem first_class_size119 : (support119.filter (fun x => coloring119 x = 0)).card = 24 := by decide

#print axioms chromatic119
#print axioms first_class_size119

def support120 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 14, 15, 16, 18, 19, 26, 27, 29, 30, 32, 33, 34, 37, 46, 52, 53, 54, 56, 61, 63, 64, 67, 68, 69, 73, 81, 84, 87, 88, 91, 96, 97, 98, 102, 103, 104, 106, 107, 111, 113, 114, 116, 119, 120] : List ℕ).toFinset

def coloring120 (x : ℕ) : Fin 3 :=
  if (0x12800309900219014000042c080168 : ℕ).testBit x then 0 else
  if (0x8408c4000200202000402300014006 : ℕ).testBit x then 1 else 2

theorem upper120 : Colorable support120 3 :=
  Or.inr ⟨coloring120, by decide⟩

theorem lower120 : ¬ Colorable support120 2 := by
  apply noTwo_of_fixed 61 (by decide)
  intro f hf h0
  have e1 : ¬ (f 1 = f 3 ∧ f 3 = f 5) :=
    hf 1 (by decide) 3 (by decide) (by decide) (by decide)
  have e5 : ¬ (f 1 = f 15 ∧ f 15 = f 29) :=
    hf 1 (by decide) 15 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 1 = f 27 ∧ f 27 = f 53) :=
    hf 1 (by decide) 27 (by decide) (by decide) (by decide)
  have e9 : ¬ (f 1 = f 34 ∧ f 34 = f 67) :=
    hf 1 (by decide) 34 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 2 = f 8 ∧ f 8 = f 14) :=
    hf 2 (by decide) 8 (by decide) (by decide) (by decide)
  have e27 : ¬ (f 2 = f 61 ∧ f 61 = f 120) :=
    hf 2 (by decide) 61 (by decide) (by decide) (by decide)
  have e29 : ¬ (f 3 = f 9 ∧ f 9 = f 15) :=
    hf 3 (by decide) 9 (by decide) (by decide) (by decide)
  have e34 : ¬ (f 3 = f 33 ∧ f 33 = f 63) :=
    hf 3 (by decide) 33 (by decide) (by decide) (by decide)
  have e35 : ¬ (f 3 = f 53 ∧ f 53 = f 103) :=
    hf 3 (by decide) 53 (by decide) (by decide) (by decide)
  have e36 : ¬ (f 3 = f 61 ∧ f 61 = f 119) :=
    hf 3 (by decide) 61 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 5 = f 29 ∧ f 29 = f 53) :=
    hf 5 (by decide) 29 (by decide) (by decide) (by decide)
  have e40 : ¬ (f 5 = f 33 ∧ f 33 = f 61) :=
    hf 5 (by decide) 33 (by decide) (by decide) (by decide)
  have e64 : ¬ (f 8 = f 53 ∧ f 53 = f 98) :=
    hf 8 (by decide) 53 (by decide) (by decide) (by decide)
  have e67 : ¬ (f 8 = f 64 ∧ f 64 = f 120) :=
    hf 8 (by decide) 64 (by decide) (by decide) (by decide)
  have e74 : ¬ (f 9 = f 64 ∧ f 64 = f 119) :=
    hf 9 (by decide) 64 (by decide) (by decide) (by decide)
  have e82 : ¬ (f 14 = f 67 ∧ f 67 = f 120) :=
    hf 14 (by decide) 67 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 15 = f 34 ∧ f 34 = f 53) :=
    hf 15 (by decide) 34 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 15 = f 61 ∧ f 61 = f 107) :=
    hf 15 (by decide) 61 (by decide) (by decide) (by decide)
  have e89 : ¬ (f 15 = f 64 ∧ f 64 = f 113) :=
    hf 15 (by decide) 64 (by decide) (by decide) (by decide)
  have e90 : ¬ (f 15 = f 67 ∧ f 67 = f 119) :=
    hf 15 (by decide) 67 (by decide) (by decide) (by decide)
  have e117 : ¬ (f 27 = f 67 ∧ f 67 = f 107) :=
    hf 27 (by decide) 67 (by decide) (by decide) (by decide)
  have e119 : ¬ (f 27 = f 73 ∧ f 73 = f 119) :=
    hf 27 (by decide) 73 (by decide) (by decide) (by decide)
  have e136 : ¬ (f 33 = f 53 ∧ f 53 = f 73) :=
    hf 33 (by decide) 53 (by decide) (by decide) (by decide)
  have e138 : ¬ (f 33 = f 73 ∧ f 73 = f 113) :=
    hf 33 (by decide) 73 (by decide) (by decide) (by decide)
  have e153 : ¬ (f 53 = f 63 ∧ f 63 = f 73) :=
    hf 53 (by decide) 63 (by decide) (by decide) (by decide)
  have e154 : ¬ (f 53 = f 67 ∧ f 67 = f 81) :=
    hf 53 (by decide) 67 (by decide) (by decide) (by decide)
  have e161 : ¬ (f 61 = f 64 ∧ f 64 = f 67) :=
    hf 61 (by decide) 64 (by decide) (by decide) (by decide)
  have e162 : ¬ (f 61 = f 67 ∧ f 67 = f 73) :=
    hf 61 (by decide) 67 (by decide) (by decide) (by decide)
  have e164 : ¬ (f 61 = f 87 ∧ f 87 = f 113) :=
    hf 61 (by decide) 87 (by decide) (by decide) (by decide)
  have e169 : ¬ (f 64 = f 81 ∧ f 81 = f 98) :=
    hf 64 (by decide) 81 (by decide) (by decide) (by decide)
  have e172 : ¬ (f 67 = f 87 ∧ f 87 = f 107) :=
    hf 67 (by decide) 87 (by decide) (by decide) (by decide)
  have e185 : ¬ (f 87 = f 103 ∧ f 103 = f 119) :=
    hf 87 (by decide) 103 (by decide) (by decide) (by decide)
  have e206 : ¬ (f 107 = f 113 ∧ f 113 = f 119) :=
    hf 107 (by decide) 113 (by decide) (by decide) (by decide)
  rcases colors2 (f 67) with h1 | h2
  ·
    have h3 : f 64 = 1 := (colors2 _).resolve_left (forbid1 e161 h0 h1)
    have h4 : f 73 = 1 := (colors2 _).resolve_left (forbid2 e162 h0 h1)
    rcases colors2 (f 53) with h5 | h6
    ·
      have h8 : f 81 = 1 := (colors2 _).resolve_left (forbid2 e154 h5 h1)
      have h9 : f 98 = 0 := (colors2 _).resolve_right (forbid2 e169 h3 h8)
      have h10 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e64 h5 h9)
      have h11 : f 120 = 0 := (colors2 _).resolve_right (forbid2 e67 h10 h3)
      have h12 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e27 h0 h11)
      have h13 : f 14 = 1 := (colors2 _).resolve_left (forbid0 e82 h1 h11)
      exact e16 ⟨h12.trans h10.symm, h10.trans h13.symm⟩
    ·
      have h15 : f 33 = 0 := (colors2 _).resolve_right (forbid0 e136 h6 h4)
      have h16 : f 63 = 0 := (colors2 _).resolve_right (forbid1 e153 h6 h4)
      have h17 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e34 h15 h16)
      have h18 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e40 h15 h0)
      have h19 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e1 h17 h18)
      have h21 : f 29 = 0 := (colors2 _).resolve_right (forbid1 e39 h18 h6)
      have h22 : f 15 = 1 := (colors2 _).resolve_left (forbid1 e5 h19 h21)
      have h24 : f 34 = 1 := (colors2 _).resolve_left (forbid1 e9 h19 h1)
      exact e84 ⟨h22.trans h24.symm, h24.trans h6.symm⟩
  ·
    rcases colors2 (f 107) with h34 | h35
    ·
      have h36 : f 15 = 1 := (colors2 _).resolve_left (forbid0 e87 h0 h34)
      have h38 : f 119 = 0 := (colors2 _).resolve_right (forbid2 e90 h36 h2)
      have h39 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e36 h0 h38)
      have h40 : f 113 = 1 := (colors2 _).resolve_left (forbid1 e206 h34 h38)
      have h41 : f 9 = 0 := (colors2 _).resolve_right (forbid1 e29 h39 h36)
      have h43 : f 64 = 0 := (colors2 _).resolve_right (forbid1 e89 h36 h40)
      exact e74 ⟨h41.trans h43.symm, h43.trans h38.symm⟩
    ·
      have h45 : f 27 = 0 := (colors2 _).resolve_right (forbid0 e117 h2 h35)
      have h46 : f 87 = 0 := (colors2 _).resolve_right (forbid1 e172 h2 h35)
      have h47 : f 113 = 1 := (colors2 _).resolve_left (forbid2 e164 h0 h46)
      have h48 : f 119 = 0 := (colors2 _).resolve_right (forbid2 e206 h35 h47)
      have h49 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e36 h0 h48)
      have h50 : f 73 = 1 := (colors2 _).resolve_left (forbid1 e119 h45 h48)
      have h51 : f 103 = 1 := (colors2 _).resolve_left (forbid1 e185 h46 h48)
      have h52 : f 53 = 0 := (colors2 _).resolve_right (forbid1 e35 h49 h51)
      have h53 : f 33 = 0 := (colors2 _).resolve_right (forbid0 e138 h50 h47)
      have h56 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e7 h45 h52)
      have h60 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e40 h53 h0)
      exact e1 ⟨h56.trans h49.symm, h49.trans h60.symm⟩

theorem chromatic120 : Exact support120 3 :=
  exact_succ (k := 2) upper120 lower120
theorem first_class_size120 : (support120.filter (fun x => coloring120 x = 0)).card = 24 := by decide

#print axioms chromatic120
#print axioms first_class_size120

def support121 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 16, 17, 19, 27, 29, 30, 34, 35, 36, 40, 47, 48, 50, 52, 55, 56, 57, 61, 65, 66, 68, 73, 79, 88, 89, 91, 92, 93, 97, 99, 100, 102, 103, 104, 112, 113, 114, 116, 117, 119, 120, 121] : List ℕ).toFinset

def coloring121 (x : ℕ) : Fin 3 :=
  if (0x316011a0a0000000091811828010302 : ℕ).testBit x then 0 else
  if (0x800040200082042200000400088440 : ℕ).testBit x then 1 else 2

theorem upper121 : Colorable support121 3 :=
  Or.inr ⟨coloring121, by decide⟩

theorem lower121 : ¬ Colorable support121 2 := by
  apply noTwo_of_fixed 61 (by decide)
  intro f hf h0
  have e2 : ¬ (f 1 = f 5 ∧ f 5 = f 9) :=
    hf 1 (by decide) 5 (by decide) (by decide) (by decide)
  have e4 : ¬ (f 1 = f 9 ∧ f 9 = f 17) :=
    hf 1 (by decide) 9 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 1 = f 29 ∧ f 29 = f 57) :=
    hf 1 (by decide) 29 (by decide) (by decide) (by decide)
  have e13 : ¬ (f 1 = f 61 ∧ f 61 = f 121) :=
    hf 1 (by decide) 61 (by decide) (by decide) (by decide)
  have e42 : ¬ (f 5 = f 17 ∧ f 17 = f 29) :=
    hf 5 (by decide) 17 (by decide) (by decide) (by decide)
  have e44 : ¬ (f 5 = f 35 ∧ f 35 = f 65) :=
    hf 5 (by decide) 35 (by decide) (by decide) (by decide)
  have e45 : ¬ (f 5 = f 47 ∧ f 47 = f 89) :=
    hf 5 (by decide) 47 (by decide) (by decide) (by decide)
  have e66 : ¬ (f 9 = f 35 ∧ f 35 = f 61) :=
    hf 9 (by decide) 35 (by decide) (by decide) (by decide)
  have e69 : ¬ (f 9 = f 61 ∧ f 61 = f 113) :=
    hf 9 (by decide) 61 (by decide) (by decide) (by decide)
  have e70 : ¬ (f 9 = f 65 ∧ f 65 = f 121) :=
    hf 9 (by decide) 65 (by decide) (by decide) (by decide)
  have e111 : ¬ (f 29 = f 47 ∧ f 47 = f 65) :=
    hf 29 (by decide) 47 (by decide) (by decide) (by decide)
  have e112 : ¬ (f 29 = f 61 ∧ f 61 = f 93) :=
    hf 29 (by decide) 61 (by decide) (by decide) (by decide)
  have e150 : ¬ (f 57 = f 61 ∧ f 61 = f 65) :=
    hf 57 (by decide) 61 (by decide) (by decide) (by decide)
  have e155 : ¬ (f 57 = f 89 ∧ f 89 = f 121) :=
    hf 57 (by decide) 89 (by decide) (by decide) (by decide)
  have e157 : ¬ (f 61 = f 89 ∧ f 89 = f 117) :=
    hf 61 (by decide) 89 (by decide) (by decide) (by decide)
  have e158 : ¬ (f 61 = f 91 ∧ f 91 = f 121) :=
    hf 61 (by decide) 91 (by decide) (by decide) (by decide)
  have e160 : ¬ (f 65 = f 89 ∧ f 89 = f 113) :=
    hf 65 (by decide) 89 (by decide) (by decide) (by decide)
  have e161 : ¬ (f 65 = f 91 ∧ f 91 = f 117) :=
    hf 65 (by decide) 91 (by decide) (by decide) (by decide)
  have e163 : ¬ (f 65 = f 93 ∧ f 93 = f 121) :=
    hf 65 (by decide) 93 (by decide) (by decide) (by decide)
  have e203 : ¬ (f 113 = f 117 ∧ f 117 = f 121) :=
    hf 113 (by decide) 117 (by decide) (by decide) (by decide)
  rcases colors2 (f 65) with h1 | h2
  ·
    have h3 : f 57 = 1 := (colors2 _).resolve_left (forbid0 e150 h0 h1)
    rcases colors2 (f 121) with h4 | h5
    ·
      have h6 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e13 h0 h4)
      have h7 : f 9 = 1 := (colors2 _).resolve_left (forbid0 e70 h1 h4)
      have h10 : f 5 = 0 := (colors2 _).resolve_right (forbid1 e2 h6 h7)
      have h11 : f 17 = 0 := (colors2 _).resolve_right (forbid2 e4 h6 h7)
      have h12 : f 29 = 0 := (colors2 _).resolve_right (forbid1 e7 h6 h3)
      exact e42 ⟨h10.trans h11.symm, h11.trans h12.symm⟩
    ·
      have h18 : f 89 = 0 := (colors2 _).resolve_right (forbid1 e155 h3 h5)
      have h19 : f 117 = 1 := (colors2 _).resolve_left (forbid2 e157 h0 h18)
      have h20 : f 113 = 1 := (colors2 _).resolve_left (forbid2 e160 h1 h18)
      exact e203 ⟨h20.trans h19.symm, h19.trans h5.symm⟩
  ·
    rcases colors2 (f 121) with h21 | h22
    ·
      have h24 : f 91 = 1 := (colors2 _).resolve_left (forbid1 e158 h0 h21)
      have h25 : f 117 = 0 := (colors2 _).resolve_right (forbid2 e161 h2 h24)
      have h27 : f 89 = 1 := (colors2 _).resolve_left (forbid1 e157 h0 h25)
      have h28 : f 113 = 1 := (colors2 _).resolve_left (forbid0 e203 h25 h21)
      exact e160 ⟨h2.trans h27.symm, h27.trans h28.symm⟩
    ·
      have h35 : f 9 = 0 := (colors2 _).resolve_right (forbid0 e70 h2 h22)
      have h36 : f 93 = 0 := (colors2 _).resolve_right (forbid1 e163 h2 h22)
      have h37 : f 35 = 1 := (colors2 _).resolve_left (forbid1 e66 h35 h0)
      have h38 : f 113 = 1 := (colors2 _).resolve_left (forbid2 e69 h35 h0)
      have h39 : f 29 = 1 := (colors2 _).resolve_left (forbid0 e112 h0 h36)
      have h40 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e44 h37 h2)
      have h43 : f 89 = 0 := (colors2 _).resolve_right (forbid1 e160 h2 h38)
      have h45 : f 47 = 0 := (colors2 _).resolve_right (forbid1 e111 h39 h2)
      exact e45 ⟨h40.trans h45.symm, h45.trans h43.symm⟩

theorem chromatic121 : Exact support121 3 :=
  exact_succ (k := 2) upper121 lower121
theorem first_class_size121 : (support121.filter (fun x => coloring121 x = 0)).card = 24 := by decide

#print axioms chromatic121
#print axioms first_class_size121

def support122 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 15, 16, 18, 19, 20, 24, 26, 27, 29, 30, 31, 40, 45, 47, 48, 53, 54, 55, 57, 58, 62, 64, 65, 67, 71, 73, 74, 93, 95, 96, 98, 99, 100, 104, 106, 107, 109, 110, 111, 115, 117, 118, 120, 121, 122] : List ℕ).toFinset

def coloring122 (x : ℕ) : Fin 3 :=
  if (0x468a40c200000000481a1002c198104 : ℕ).testBit x then 0 else
  if (0x3000810000006090220000040040220 : ℕ).testBit x then 1 else 2

theorem upper122 : Colorable support122 3 :=
  Or.inr ⟨coloring122, by decide⟩

theorem lower122 : ¬ Colorable support122 2 := by
  apply noTwo_of_fixed 30 (by decide)
  intro f hf h0
  have e0 : ¬ (f 1 = f 2 ∧ f 2 = f 3) :=
    hf 1 (by decide) 2 (by decide) (by decide) (by decide)
  have e2 : ¬ (f 1 = f 5 ∧ f 5 = f 9) :=
    hf 1 (by decide) 5 (by decide) (by decide) (by decide)
  have e3 : ¬ (f 1 = f 8 ∧ f 8 = f 15) :=
    hf 1 (by decide) 8 (by decide) (by decide) (by decide)
  have e5 : ¬ (f 1 = f 16 ∧ f 16 = f 31) :=
    hf 1 (by decide) 16 (by decide) (by decide) (by decide)
  have e6 : ¬ (f 1 = f 24 ∧ f 24 = f 47) :=
    hf 1 (by decide) 24 (by decide) (by decide) (by decide)
  have e14 : ¬ (f 2 = f 5 ∧ f 5 = f 8) :=
    hf 2 (by decide) 5 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 2 = f 9 ∧ f 9 = f 16) :=
    hf 2 (by decide) 9 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 2 = f 16 ∧ f 16 = f 30) :=
    hf 2 (by decide) 16 (by decide) (by decide) (by decide)
  have e22 : ¬ (f 3 = f 9 ∧ f 9 = f 15) :=
    hf 3 (by decide) 9 (by decide) (by decide) (by decide)
  have e32 : ¬ (f 5 = f 16 ∧ f 16 = f 27) :=
    hf 5 (by decide) 16 (by decide) (by decide) (by decide)
  have e40 : ¬ (f 6 = f 15 ∧ f 15 = f 24) :=
    hf 6 (by decide) 15 (by decide) (by decide) (by decide)
  have e44 : ¬ (f 6 = f 30 ∧ f 30 = f 54) :=
    hf 6 (by decide) 30 (by decide) (by decide) (by decide)
  have e51 : ¬ (f 8 = f 16 ∧ f 16 = f 24) :=
    hf 8 (by decide) 16 (by decide) (by decide) (by decide)
  have e52 : ¬ (f 8 = f 19 ∧ f 19 = f 30) :=
    hf 8 (by decide) 19 (by decide) (by decide) (by decide)
  have e53 : ¬ (f 8 = f 24 ∧ f 24 = f 40) :=
    hf 8 (by decide) 24 (by decide) (by decide) (by decide)
  have e60 : ¬ (f 9 = f 18 ∧ f 18 = f 27) :=
    hf 9 (by decide) 18 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 9 = f 20 ∧ f 20 = f 31) :=
    hf 9 (by decide) 20 (by decide) (by decide) (by decide)
  have e71 : ¬ (f 15 = f 31 ∧ f 31 = f 47) :=
    hf 15 (by decide) 31 (by decide) (by decide) (by decide)
  have e78 : ¬ (f 16 = f 18 ∧ f 18 = f 20) :=
    hf 16 (by decide) 18 (by decide) (by decide) (by decide)
  have e79 : ¬ (f 16 = f 20 ∧ f 20 = f 24) :=
    hf 16 (by decide) 20 (by decide) (by decide) (by decide)
  have e80 : ¬ (f 16 = f 40 ∧ f 40 = f 64) :=
    hf 16 (by decide) 40 (by decide) (by decide) (by decide)
  have e86 : ¬ (f 18 = f 24 ∧ f 24 = f 30) :=
    hf 18 (by decide) 24 (by decide) (by decide) (by decide)
  have e93 : ¬ (f 19 = f 24 ∧ f 24 = f 29) :=
    hf 19 (by decide) 24 (by decide) (by decide) (by decide)
  have e96 : ¬ (f 19 = f 64 ∧ f 64 = f 109) :=
    hf 19 (by decide) 64 (by decide) (by decide) (by decide)
  have e98 : ¬ (f 19 = f 67 ∧ f 67 = f 115) :=
    hf 19 (by decide) 67 (by decide) (by decide) (by decide)
  have e99 : ¬ (f 20 = f 30 ∧ f 30 = f 40) :=
    hf 20 (by decide) 30 (by decide) (by decide) (by decide)
  have e105 : ¬ (f 24 = f 27 ∧ f 27 = f 30) :=
    hf 24 (by decide) 27 (by decide) (by decide) (by decide)
  have e107 : ¬ (f 24 = f 64 ∧ f 64 = f 104) :=
    hf 24 (by decide) 64 (by decide) (by decide) (by decide)
  have e109 : ¬ (f 24 = f 67 ∧ f 67 = f 110) :=
    hf 24 (by decide) 67 (by decide) (by decide) (by decide)
  have e118 : ¬ (f 27 = f 29 ∧ f 29 = f 31) :=
    hf 27 (by decide) 29 (by decide) (by decide) (by decide)
  have e121 : ¬ (f 27 = f 67 ∧ f 67 = f 107) :=
    hf 27 (by decide) 67 (by decide) (by decide) (by decide)
  have e122 : ¬ (f 27 = f 71 ∧ f 71 = f 115) :=
    hf 27 (by decide) 71 (by decide) (by decide) (by decide)
  have e124 : ¬ (f 29 = f 30 ∧ f 30 = f 31) :=
    hf 29 (by decide) 30 (by decide) (by decide) (by decide)
  have e130 : ¬ (f 30 = f 47 ∧ f 47 = f 64) :=
    hf 30 (by decide) 47 (by decide) (by decide) (by decide)
  have e133 : ¬ (f 30 = f 67 ∧ f 67 = f 104) :=
    hf 30 (by decide) 67 (by decide) (by decide) (by decide)
  have e138 : ¬ (f 31 = f 71 ∧ f 71 = f 111) :=
    hf 31 (by decide) 71 (by decide) (by decide) (by decide)
  have e141 : ¬ (f 40 = f 47 ∧ f 47 = f 54) :=
    hf 40 (by decide) 47 (by decide) (by decide) (by decide)
  have e191 : ¬ (f 104 = f 107 ∧ f 107 = f 110) :=
    hf 104 (by decide) 107 (by decide) (by decide) (by decide)
  have e195 : ¬ (f 109 = f 110 ∧ f 110 = f 111) :=
    hf 109 (by decide) 110 (by decide) (by decide) (by decide)
  rcases colors2 (f 24) with h1 | h2
  ·
    have h3 : f 18 = 1 := (colors2 _).resolve_left (forbid0 e86 h1 h0)
    have h4 : f 27 = 1 := (colors2 _).resolve_left (forbid1 e105 h1 h0)
    have h5 : f 9 = 0 := (colors2 _).resolve_right (forbid0 e60 h3 h4)
    rcases colors2 (f 16) with h6 | h7
    ·
      have h8 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e15 h5 h6)
      have h9 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e51 h6 h1)
      have h11 : f 5 = 0 := (colors2 _).resolve_right (forbid1 e14 h8 h9)
      have h13 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e2 h11 h5)
      have h16 : f 3 = 0 := (colors2 _).resolve_right (forbid2 e0 h13 h8)
      have h17 : f 15 = 0 := (colors2 _).resolve_right (forbid2 e3 h13 h9)
      exact e22 ⟨h16.trans h5.symm, h5.trans h17.symm⟩
    ·
      have h24 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e32 h7 h4)
      have h25 : f 20 = 0 := (colors2 _).resolve_right (forbid2 e78 h7 h3)
      have h26 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e2 h24 h5)
      have h28 : f 31 = 1 := (colors2 _).resolve_left (forbid2 e62 h5 h25)
      exact e5 ⟨h26.trans h7.symm, h7.trans h28.symm⟩
  ·
    rcases colors2 (f 16) with h30 | h31
    ·
      have h32 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e16 h30 h0)
      rcases colors2 (f 64) with h33 | h34
      ·
        have h35 : f 40 = 1 := (colors2 _).resolve_left (forbid1 e80 h30 h33)
        have h36 : f 47 = 1 := (colors2 _).resolve_left (forbid1 e130 h0 h33)
        have h38 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e53 h2 h35)
        have h39 : f 54 = 0 := (colors2 _).resolve_right (forbid2 e141 h35 h36)
        have h40 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e6 h2 h36)
        have h41 : f 15 = 1 := (colors2 _).resolve_left (forbid2 e3 h40 h38)
        have h47 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e44 h0 h39)
        exact e40 ⟨h47.trans h41.symm, h41.trans h2.symm⟩
      ·
        have h49 : f 104 = 0 := (colors2 _).resolve_right (forbid2 e107 h2 h34)
        have h50 : f 67 = 1 := (colors2 _).resolve_left (forbid1 e133 h0 h49)
        have h51 : f 110 = 0 := (colors2 _).resolve_right (forbid2 e109 h2 h50)
        have h53 : f 107 = 1 := (colors2 _).resolve_left (forbid1 e191 h49 h51)
        have h54 : f 27 = 0 := (colors2 _).resolve_right (forbid0 e121 h50 h53)
        have h55 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e32 h30 h54)
        have h56 : f 8 = 0 := (colors2 _).resolve_right (forbid2 e14 h32 h55)
        have h57 : f 19 = 1 := (colors2 _).resolve_left (forbid1 e52 h56 h0)
        have h58 : f 29 = 0 := (colors2 _).resolve_right (forbid2 e93 h57 h2)
        have h59 : f 109 = 0 := (colors2 _).resolve_right (forbid2 e96 h57 h34)
        have h60 : f 115 = 0 := (colors2 _).resolve_right (forbid2 e98 h57 h50)
        have h62 : f 31 = 1 := (colors2 _).resolve_left (forbid2 e118 h54 h58)
        have h64 : f 111 = 1 := (colors2 _).resolve_left (forbid2 e195 h59 h51)
        have h66 : f 71 = 1 := (colors2 _).resolve_left (forbid1 e122 h54 h60)
        exact e138 ⟨h62.trans h66.symm, h66.trans h64.symm⟩
    ·
      have h77 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e51 h31 h2)
      have h78 : f 20 = 0 := (colors2 _).resolve_right (forbid1 e79 h31 h2)
      have h79 : f 19 = 1 := (colors2 _).resolve_left (forbid1 e52 h77 h0)
      have h80 : f 40 = 1 := (colors2 _).resolve_left (forbid2 e99 h78 h0)
      have h81 : f 29 = 0 := (colors2 _).resolve_right (forbid2 e93 h79 h2)
      have h82 : f 64 = 0 := (colors2 _).resolve_right (forbid2 e80 h31 h80)
      have h83 : f 31 = 1 := (colors2 _).resolve_left (forbid2 e124 h81 h0)
      have h86 : f 47 = 1 := (colors2 _).resolve_left (forbid1 e130 h0 h82)
      have h88 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e5 h31 h83)
      have h89 : f 15 = 0 := (colors2 _).resolve_right (forbid0 e71 h83 h86)
      exact e3 ⟨h88.trans h77.symm, h77.trans h89.symm⟩

theorem chromatic122 : Exact support122 3 :=
  exact_succ (k := 2) upper122 lower122
theorem first_class_size122 : (support122.filter (fun x => coloring122 x = 0)).card = 25 := by decide

#print axioms chromatic122
#print axioms first_class_size122

def support123 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 10, 16, 17, 18, 21, 22, 23, 25, 30, 31, 32, 34, 35, 48, 51, 53, 55, 56, 58, 59, 60, 66, 67, 69, 70, 72, 73, 77, 79, 90, 94, 95, 97, 101, 102, 104, 105, 106, 114, 115, 116, 118, 119, 121, 122, 123] : List ℕ).toFinset

def coloring123 (x : ℕ) : Fin 3 :=
  if (0xcc002420000202c0d01000402c60168 : ℕ).testBit x then 0 else
  if (0x20805208000834010a0000140000402 : ℕ).testBit x then 1 else 2

theorem upper123 : Colorable support123 3 :=
  Or.inr ⟨coloring123, by decide⟩

theorem lower123 : ¬ Colorable support123 2 := by
  apply noTwo_of_fixed 60 (by decide)
  intro f hf h0
  have e0 : ¬ (f 1 = f 2 ∧ f 2 = f 3) :=
    hf 1 (by decide) 2 (by decide) (by decide) (by decide)
  have e4 : ¬ (f 1 = f 30 ∧ f 30 = f 59) :=
    hf 1 (by decide) 30 (by decide) (by decide) (by decide)
  have e10 : ¬ (f 1 = f 58 ∧ f 58 = f 115) :=
    hf 1 (by decide) 58 (by decide) (by decide) (by decide)
  have e12 : ¬ (f 2 = f 5 ∧ f 5 = f 8) :=
    hf 2 (by decide) 5 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 2 = f 16 ∧ f 16 = f 30) :=
    hf 2 (by decide) 16 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 2 = f 17 ∧ f 17 = f 32) :=
    hf 2 (by decide) 17 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 2 = f 25 ∧ f 25 = f 48) :=
    hf 2 (by decide) 25 (by decide) (by decide) (by decide)
  have e20 : ¬ (f 2 = f 31 ∧ f 31 = f 60) :=
    hf 2 (by decide) 31 (by decide) (by decide) (by decide)
  have e21 : ¬ (f 2 = f 34 ∧ f 34 = f 66) :=
    hf 2 (by decide) 34 (by decide) (by decide) (by decide)
  have e22 : ¬ (f 2 = f 48 ∧ f 48 = f 94) :=
    hf 2 (by decide) 48 (by decide) (by decide) (by decide)
  have e23 : ¬ (f 2 = f 53 ∧ f 53 = f 104) :=
    hf 2 (by decide) 53 (by decide) (by decide) (by decide)
  have e26 : ¬ (f 2 = f 60 ∧ f 60 = f 118) :=
    hf 2 (by decide) 60 (by decide) (by decide) (by decide)
  have e28 : ¬ (f 3 = f 17 ∧ f 17 = f 31) :=
    hf 3 (by decide) 17 (by decide) (by decide) (by decide)
  have e31 : ¬ (f 3 = f 59 ∧ f 59 = f 115) :=
    hf 3 (by decide) 59 (by decide) (by decide) (by decide)
  have e33 : ¬ (f 5 = f 30 ∧ f 30 = f 55) :=
    hf 5 (by decide) 30 (by decide) (by decide) (by decide)
  have e44 : ¬ (f 6 = f 55 ∧ f 55 = f 104) :=
    hf 6 (by decide) 55 (by decide) (by decide) (by decide)
  have e46 : ¬ (f 6 = f 60 ∧ f 60 = f 114) :=
    hf 6 (by decide) 60 (by decide) (by decide) (by decide)
  have e49 : ¬ (f 8 = f 34 ∧ f 34 = f 60) :=
    hf 8 (by decide) 34 (by decide) (by decide) (by decide)
  have e65 : ¬ (f 16 = f 53 ∧ f 53 = f 90) :=
    hf 16 (by decide) 53 (by decide) (by decide) (by decide)
  have e68 : ¬ (f 16 = f 60 ∧ f 60 = f 104) :=
    hf 16 (by decide) 60 (by decide) (by decide) (by decide)
  have e106 : ¬ (f 25 = f 30 ∧ f 30 = f 35) :=
    hf 25 (by decide) 30 (by decide) (by decide) (by decide)
  have e112 : ¬ (f 30 = f 31 ∧ f 31 = f 32) :=
    hf 30 (by decide) 31 (by decide) (by decide) (by decide)
  have e114 : ¬ (f 30 = f 48 ∧ f 48 = f 66) :=
    hf 30 (by decide) 48 (by decide) (by decide) (by decide)
  have e116 : ¬ (f 30 = f 60 ∧ f 60 = f 90) :=
    hf 30 (by decide) 60 (by decide) (by decide) (by decide)
  have e118 : ¬ (f 30 = f 67 ∧ f 67 = f 104) :=
    hf 30 (by decide) 67 (by decide) (by decide) (by decide)
  have e131 : ¬ (f 34 = f 69 ∧ f 69 = f 104) :=
    hf 34 (by decide) 69 (by decide) (by decide) (by decide)
  have e137 : ¬ (f 35 = f 77 ∧ f 77 = f 119) :=
    hf 35 (by decide) 77 (by decide) (by decide) (by decide)
  have e141 : ¬ (f 48 = f 60 ∧ f 60 = f 72) :=
    hf 48 (by decide) 60 (by decide) (by decide) (by decide)
  have e142 : ¬ (f 48 = f 69 ∧ f 69 = f 90) :=
    hf 48 (by decide) 69 (by decide) (by decide) (by decide)
  have e150 : ¬ (f 53 = f 60 ∧ f 60 = f 67) :=
    hf 53 (by decide) 60 (by decide) (by decide) (by decide)
  have e159 : ¬ (f 58 = f 59 ∧ f 59 = f 60) :=
    hf 58 (by decide) 59 (by decide) (by decide) (by decide)
  have e166 : ¬ (f 60 = f 77 ∧ f 77 = f 94) :=
    hf 60 (by decide) 77 (by decide) (by decide) (by decide)
  have e167 : ¬ (f 66 = f 69 ∧ f 69 = f 72) :=
    hf 66 (by decide) 69 (by decide) (by decide) (by decide)
  have e168 : ¬ (f 66 = f 90 ∧ f 90 = f 114) :=
    hf 66 (by decide) 90 (by decide) (by decide) (by decide)
  have e176 : ¬ (f 69 = f 94 ∧ f 94 = f 119) :=
    hf 69 (by decide) 94 (by decide) (by decide) (by decide)
  have e189 : ¬ (f 90 = f 104 ∧ f 104 = f 118) :=
    hf 90 (by decide) 104 (by decide) (by decide) (by decide)
  rcases colors2 (f 2) with h1 | h2
  ·
    have h3 : f 31 = 1 := (colors2 _).resolve_left (forbid1 e20 h1 h0)
    have h4 : f 118 = 1 := (colors2 _).resolve_left (forbid2 e26 h1 h0)
    rcases colors2 (f 30) with h5 | h6
    ·
      have h7 : f 16 = 1 := (colors2 _).resolve_left (forbid1 e15 h1 h5)
      have h9 : f 90 = 1 := (colors2 _).resolve_left (forbid2 e116 h5 h0)
      have h11 : f 53 = 0 := (colors2 _).resolve_right (forbid1 e65 h7 h9)
      have h14 : f 104 = 0 := (colors2 _).resolve_right (forbid1 e189 h9 h4)
      exact e23 ⟨h1.trans h11.symm, h11.trans h14.symm⟩
    ·
      have h20 : f 32 = 0 := (colors2 _).resolve_right (forbid2 e112 h6 h3)
      have h21 : f 17 = 1 := (colors2 _).resolve_left (forbid1 e16 h1 h20)
      have h22 : f 3 = 0 := (colors2 _).resolve_right (forbid0 e28 h21 h3)
      have h23 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e0 h1 h22)
      have h25 : f 59 = 0 := (colors2 _).resolve_right (forbid2 e4 h23 h6)
      have h30 : f 115 = 1 := (colors2 _).resolve_left (forbid2 e31 h22 h25)
      have h32 : f 58 = 1 := (colors2 _).resolve_left (forbid0 e159 h25 h0)
      exact e10 ⟨h23.trans h32.symm, h32.trans h30.symm⟩
  ·
    rcases colors2 (f 30) with h42 | h43
    ·
      have h44 : f 90 = 1 := (colors2 _).resolve_left (forbid2 e116 h42 h0)
      rcases colors2 (f 48) with h45 | h46
      ·
        have h47 : f 66 = 1 := (colors2 _).resolve_left (forbid2 e114 h42 h45)
        have h48 : f 72 = 1 := (colors2 _).resolve_left (forbid2 e141 h45 h0)
        have h49 : f 34 = 0 := (colors2 _).resolve_right (forbid1 e21 h2 h47)
        have h50 : f 69 = 0 := (colors2 _).resolve_right (forbid1 e167 h47 h48)
        have h51 : f 114 = 0 := (colors2 _).resolve_right (forbid2 e168 h47 h44)
        have h52 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e49 h49 h0)
        have h54 : f 104 = 1 := (colors2 _).resolve_left (forbid2 e131 h49 h50)
        have h56 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e46 h0 h51)
        have h57 : f 5 = 0 := (colors2 _).resolve_right (forbid1 e12 h2 h52)
        have h65 : f 55 = 0 := (colors2 _).resolve_right (forbid1 e44 h56 h54)
        exact e33 ⟨h57.trans h42.symm, h42.trans h65.symm⟩
      ·
        have h68 : f 25 = 0 := (colors2 _).resolve_right (forbid1 e18 h2 h46)
        have h69 : f 94 = 0 := (colors2 _).resolve_right (forbid2 e22 h2 h46)
        have h71 : f 69 = 0 := (colors2 _).resolve_right (forbid1 e142 h46 h44)
        have h72 : f 35 = 1 := (colors2 _).resolve_left (forbid2 e106 h68 h42)
        have h74 : f 77 = 1 := (colors2 _).resolve_left (forbid1 e166 h0 h69)
        have h75 : f 119 = 1 := (colors2 _).resolve_left (forbid2 e176 h71 h69)
        exact e137 ⟨h72.trans h74.symm, h74.trans h75.symm⟩
    ·
      have h83 : f 16 = 0 := (colors2 _).resolve_right (forbid1 e15 h2 h43)
      have h85 : f 104 = 1 := (colors2 _).resolve_left (forbid2 e68 h83 h0)
      have h88 : f 53 = 0 := (colors2 _).resolve_right (forbid1 e23 h2 h85)
      have h90 : f 67 = 0 := (colors2 _).resolve_right (forbid1 e118 h43 h85)
      exact e150 ⟨h88.trans h0.symm, h0.trans h90.symm⟩

theorem chromatic123 : Exact support123 3 :=
  exact_succ (k := 2) upper123 lower123
theorem first_class_size123 : (support123.filter (fun x => coloring123 x = 0)).card = 25 := by decide

#print axioms chromatic123
#print axioms first_class_size123

def support124 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 16, 17, 18, 20, 21, 27, 28, 30, 31, 32, 35, 49, 53, 55, 56, 58, 59, 60, 65, 66, 68, 69, 72, 73, 74, 76, 93, 94, 96, 97, 98, 102, 104, 105, 107, 108, 109, 115, 117, 119, 120, 122, 123, 124] : List ℕ).toFinset

def coloring124 (x : ℕ) : Fin 3 :=
  if (0x18802346200014220402000848130308 : ℕ).testBit x then 0 else
  if (0x1281000000001140120000180000426 : ℕ).testBit x then 1 else 2

theorem upper124 : Colorable support124 3 :=
  Or.inr ⟨coloring124, by decide⟩

theorem lower124 : ¬ Colorable support124 2 := by
  apply noTwo_of_fixed 1 (by decide)
  intro f hf h0
  have e2 : ¬ (f 1 = f 5 ∧ f 5 = f 9) :=
    hf 1 (by decide) 5 (by decide) (by decide) (by decide)
  have e5 : ¬ (f 1 = f 18 ∧ f 18 = f 35) :=
    hf 1 (by decide) 18 (by decide) (by decide) (by decide)
  have e6 : ¬ (f 1 = f 27 ∧ f 27 = f 53) :=
    hf 1 (by decide) 27 (by decide) (by decide) (by decide)
  have e8 : ¬ (f 1 = f 30 ∧ f 30 = f 59) :=
    hf 1 (by decide) 30 (by decide) (by decide) (by decide)
  have e9 : ¬ (f 1 = f 35 ∧ f 35 = f 69) :=
    hf 1 (by decide) 35 (by decide) (by decide) (by decide)
  have e11 : ¬ (f 1 = f 53 ∧ f 53 = f 105) :=
    hf 1 (by decide) 53 (by decide) (by decide) (by decide)
  have e12 : ¬ (f 1 = f 55 ∧ f 55 = f 109) :=
    hf 1 (by decide) 55 (by decide) (by decide) (by decide)
  have e14 : ¬ (f 1 = f 59 ∧ f 59 = f 117) :=
    hf 1 (by decide) 59 (by decide) (by decide) (by decide)
  have e38 : ¬ (f 5 = f 18 ∧ f 18 = f 31) :=
    hf 5 (by decide) 18 (by decide) (by decide) (by decide)
  have e42 : ¬ (f 5 = f 32 ∧ f 32 = f 59) :=
    hf 5 (by decide) 32 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 5 = f 35 ∧ f 35 = f 65) :=
    hf 5 (by decide) 35 (by decide) (by decide) (by decide)
  have e45 : ¬ (f 5 = f 55 ∧ f 55 = f 105) :=
    hf 5 (by decide) 55 (by decide) (by decide) (by decide)
  have e58 : ¬ (f 8 = f 32 ∧ f 32 = f 56) :=
    hf 8 (by decide) 32 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 8 = f 53 ∧ f 53 = f 98) :=
    hf 8 (by decide) 53 (by decide) (by decide) (by decide)
  have e65 : ¬ (f 9 = f 18 ∧ f 18 = f 27) :=
    hf 9 (by decide) 18 (by decide) (by decide) (by decide)
  have e67 : ¬ (f 9 = f 31 ∧ f 31 = f 53) :=
    hf 9 (by decide) 31 (by decide) (by decide) (by decide)
  have e71 : ¬ (f 9 = f 59 ∧ f 59 = f 109) :=
    hf 9 (by decide) 59 (by decide) (by decide) (by decide)
  have e107 : ¬ (f 27 = f 31 ∧ f 31 = f 35) :=
    hf 27 (by decide) 31 (by decide) (by decide) (by decide)
  have e109 : ¬ (f 27 = f 66 ∧ f 66 = f 105) :=
    hf 27 (by decide) 66 (by decide) (by decide) (by decide)
  have e111 : ¬ (f 27 = f 72 ∧ f 72 = f 117) :=
    hf 27 (by decide) 72 (by decide) (by decide) (by decide)
  have e121 : ¬ (f 30 = f 53 ∧ f 53 = f 76) :=
    hf 30 (by decide) 53 (by decide) (by decide) (by decide)
  have e129 : ¬ (f 32 = f 49 ∧ f 49 = f 66) :=
    hf 32 (by decide) 49 (by decide) (by decide) (by decide)
  have e130 : ¬ (f 32 = f 53 ∧ f 53 = f 74) :=
    hf 32 (by decide) 53 (by decide) (by decide) (by decide)
  have e131 : ¬ (f 32 = f 65 ∧ f 65 = f 98) :=
    hf 32 (by decide) 65 (by decide) (by decide) (by decide)
  have e137 : ¬ (f 49 = f 59 ∧ f 59 = f 69) :=
    hf 49 (by decide) 59 (by decide) (by decide) (by decide)
  have e139 : ¬ (f 53 = f 56 ∧ f 56 = f 59) :=
    hf 53 (by decide) 56 (by decide) (by decide) (by decide)
  have e140 : ¬ (f 53 = f 59 ∧ f 59 = f 65) :=
    hf 53 (by decide) 59 (by decide) (by decide) (by decide)
  have e141 : ¬ (f 53 = f 73 ∧ f 73 = f 93) :=
    hf 53 (by decide) 73 (by decide) (by decide) (by decide)
  have e145 : ¬ (f 56 = f 58 ∧ f 58 = f 60) :=
    hf 56 (by decide) 58 (by decide) (by decide) (by decide)
  have e146 : ¬ (f 56 = f 65 ∧ f 65 = f 74) :=
    hf 56 (by decide) 65 (by decide) (by decide) (by decide)
  have e151 : ¬ (f 58 = f 66 ∧ f 66 = f 74) :=
    hf 58 (by decide) 66 (by decide) (by decide) (by decide)
  have e153 : ¬ (f 59 = f 66 ∧ f 66 = f 73) :=
    hf 59 (by decide) 66 (by decide) (by decide) (by decide)
  have e154 : ¬ (f 59 = f 76 ∧ f 76 = f 93) :=
    hf 59 (by decide) 76 (by decide) (by decide) (by decide)
  have e155 : ¬ (f 60 = f 66 ∧ f 66 = f 72) :=
    hf 60 (by decide) 66 (by decide) (by decide) (by decide)
  have e157 : ¬ (f 65 = f 69 ∧ f 69 = f 73) :=
    hf 65 (by decide) 69 (by decide) (by decide) (by decide)
  have e165 : ¬ (f 69 = f 93 ∧ f 93 = f 117) :=
    hf 69 (by decide) 93 (by decide) (by decide) (by decide)
  rcases colors2 (f 59) with h1 | h2
  ·
    have h3 : f 30 = 1 := (colors2 _).resolve_left (forbid1 e8 h0 h1)
    have h4 : f 117 = 1 := (colors2 _).resolve_left (forbid2 e14 h0 h1)
    rcases colors2 (f 53) with h5 | h6
    ·
      have h7 : f 27 = 1 := (colors2 _).resolve_left (forbid1 e6 h0 h5)
      have h8 : f 105 = 1 := (colors2 _).resolve_left (forbid2 e11 h0 h5)
      have h9 : f 56 = 1 := (colors2 _).resolve_left (forbid1 e139 h5 h1)
      have h10 : f 65 = 1 := (colors2 _).resolve_left (forbid2 e140 h5 h1)
      have h11 : f 66 = 0 := (colors2 _).resolve_right (forbid1 e109 h7 h8)
      have h12 : f 72 = 0 := (colors2 _).resolve_right (forbid1 e111 h7 h4)
      have h14 : f 74 = 0 := (colors2 _).resolve_right (forbid2 e146 h9 h10)
      have h15 : f 58 = 1 := (colors2 _).resolve_left (forbid0 e151 h11 h14)
      have h17 : f 60 = 1 := (colors2 _).resolve_left (forbid0 e155 h11 h12)
      exact e145 ⟨h9.trans h15.symm, h15.trans h17.symm⟩
    ·
      have h25 : f 76 = 0 := (colors2 _).resolve_right (forbid2 e121 h3 h6)
      have h26 : f 93 = 1 := (colors2 _).resolve_left (forbid2 e154 h1 h25)
      have h27 : f 73 = 0 := (colors2 _).resolve_right (forbid1 e141 h6 h26)
      have h28 : f 69 = 0 := (colors2 _).resolve_right (forbid0 e165 h26 h4)
      have h30 : f 66 = 1 := (colors2 _).resolve_left (forbid1 e153 h1 h27)
      have h31 : f 65 = 1 := (colors2 _).resolve_left (forbid0 e157 h28 h27)
      have h32 : f 35 = 1 := (colors2 _).resolve_left (forbid1 e9 h0 h28)
      have h33 : f 49 = 1 := (colors2 _).resolve_left (forbid0 e137 h1 h28)
      have h35 : f 32 = 0 := (colors2 _).resolve_right (forbid0 e129 h33 h30)
      have h38 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e43 h32 h31)
      exact e42 ⟨h38.trans h35.symm, h35.trans h1.symm⟩
  ·
    rcases colors2 (f 53) with h46 | h47
    ·
      have h48 : f 27 = 1 := (colors2 _).resolve_left (forbid1 e6 h0 h46)
      have h49 : f 105 = 1 := (colors2 _).resolve_left (forbid2 e11 h0 h46)
      rcases colors2 (f 9) with h51 | h52
      ·
        have h53 : f 5 = 1 := (colors2 _).resolve_left (forbid1 e2 h0 h51)
        have h55 : f 31 = 1 := (colors2 _).resolve_left (forbid1 e67 h51 h46)
        have h59 : f 18 = 0 := (colors2 _).resolve_right (forbid1 e38 h53 h55)
        have h64 : f 35 = 0 := (colors2 _).resolve_right (forbid2 e107 h48 h55)
        exact e5 ⟨h0.trans h59.symm, h59.trans h64.symm⟩
      ·
        have h71 : f 18 = 0 := (colors2 _).resolve_right (forbid1 e65 h52 h48)
        have h72 : f 109 = 0 := (colors2 _).resolve_right (forbid2 e71 h52 h2)
        have h73 : f 35 = 1 := (colors2 _).resolve_left (forbid2 e5 h0 h71)
        have h74 : f 55 = 1 := (colors2 _).resolve_left (forbid1 e12 h0 h72)
        have h75 : f 31 = 0 := (colors2 _).resolve_right (forbid1 e107 h48 h73)
        have h76 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e45 h74 h49)
        exact e38 ⟨h76.trans h71.symm, h71.trans h75.symm⟩
    ·
      have h79 : f 56 = 0 := (colors2 _).resolve_right (forbid1 e139 h47 h2)
      have h80 : f 65 = 0 := (colors2 _).resolve_right (forbid2 e140 h47 h2)
      have h81 : f 74 = 1 := (colors2 _).resolve_left (forbid2 e146 h79 h80)
      have h82 : f 32 = 0 := (colors2 _).resolve_right (forbid0 e130 h47 h81)
      have h83 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e58 h82 h79)
      have h84 : f 98 = 1 := (colors2 _).resolve_left (forbid2 e131 h82 h80)
      exact e59 ⟨h83.trans h47.symm, h47.trans h84.symm⟩

theorem chromatic124 : Exact support124 3 :=
  exact_succ (k := 2) upper124 lower124
theorem first_class_size124 : (support124.filter (fun x => coloring124 x = 0)).card = 25 := by decide

#print axioms chromatic124
#print axioms first_class_size124

def support125 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 16, 17, 18, 20, 21, 27, 28, 29, 31, 32, 34, 35, 49, 53, 55, 56, 58, 59, 60, 64, 66, 70, 72, 73, 74, 92, 94, 96, 97, 99, 100, 101, 107, 108, 109, 111, 112, 114, 118, 119, 120, 122, 123, 125] : List ℕ).toFinset

def coloring125 (x : ℕ) : Fin 3 :=
  if (0x20c12822400005000522000098330504 : ℕ).testBit x then 0 else
  if (0x4009000100000051000000520040028 : ℕ).testBit x then 1 else 2

theorem upper125 : Colorable support125 3 :=
  Or.inr ⟨coloring125, by decide⟩

theorem lower125 : ¬ Colorable support125 2 := by
  apply noTwo_of_fixed 64 (by decide)
  intro f hf h0
  have e2 : ¬ (f 1 = f 5 ∧ f 5 = f 9) :=
    hf 1 (by decide) 5 (by decide) (by decide) (by decide)
  have e3 : ¬ (f 1 = f 9 ∧ f 9 = f 17) :=
    hf 1 (by decide) 9 (by decide) (by decide) (by decide)
  have e4 : ¬ (f 1 = f 16 ∧ f 16 = f 31) :=
    hf 1 (by decide) 16 (by decide) (by decide) (by decide)
  have e6 : ¬ (f 1 = f 27 ∧ f 27 = f 53) :=
    hf 1 (by decide) 27 (by decide) (by decide) (by decide)
  have e10 : ¬ (f 1 = f 56 ∧ f 56 = f 111) :=
    hf 1 (by decide) 56 (by decide) (by decide) (by decide)
  have e11 : ¬ (f 1 = f 60 ∧ f 60 = f 119) :=
    hf 1 (by decide) 60 (by decide) (by decide) (by decide)
  have e28 : ¬ (f 3 = f 17 ∧ f 17 = f 31) :=
    hf 3 (by decide) 17 (by decide) (by decide) (by decide)
  have e29 : ¬ (f 3 = f 28 ∧ f 28 = f 53) :=
    hf 3 (by decide) 28 (by decide) (by decide) (by decide)
  have e35 : ¬ (f 5 = f 16 ∧ f 16 = f 27) :=
    hf 5 (by decide) 16 (by decide) (by decide) (by decide)
  have e36 : ¬ (f 5 = f 17 ∧ f 17 = f 29) :=
    hf 5 (by decide) 17 (by decide) (by decide) (by decide)
  have e37 : ¬ (f 5 = f 18 ∧ f 18 = f 31) :=
    hf 5 (by decide) 18 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 5 = f 27 ∧ f 27 = f 49) :=
    hf 5 (by decide) 27 (by decide) (by decide) (by decide)
  have e40 : ¬ (f 5 = f 29 ∧ f 29 = f 53) :=
    hf 5 (by decide) 29 (by decide) (by decide) (by decide)
  have e42 : ¬ (f 5 = f 53 ∧ f 53 = f 101) :=
    hf 5 (by decide) 53 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 5 = f 56 ∧ f 56 = f 107) :=
    hf 5 (by decide) 56 (by decide) (by decide) (by decide)
  have e44 : ¬ (f 5 = f 58 ∧ f 58 = f 111) :=
    hf 5 (by decide) 58 (by decide) (by decide) (by decide)
  have e47 : ¬ (f 6 = f 17 ∧ f 17 = f 28) :=
    hf 6 (by decide) 17 (by decide) (by decide) (by decide)
  have e48 : ¬ (f 6 = f 20 ∧ f 20 = f 34) :=
    hf 6 (by decide) 20 (by decide) (by decide) (by decide)
  have e49 : ¬ (f 6 = f 31 ∧ f 31 = f 56) :=
    hf 6 (by decide) 31 (by decide) (by decide) (by decide)
  have e52 : ¬ (f 6 = f 49 ∧ f 49 = f 92) :=
    hf 6 (by decide) 49 (by decide) (by decide) (by decide)
  have e66 : ¬ (f 9 = f 18 ∧ f 18 = f 27) :=
    hf 9 (by decide) 18 (by decide) (by decide) (by decide)
  have e67 : ¬ (f 9 = f 20 ∧ f 20 = f 31) :=
    hf 9 (by decide) 20 (by decide) (by decide) (by decide)
  have e68 : ¬ (f 9 = f 29 ∧ f 29 = f 49) :=
    hf 9 (by decide) 29 (by decide) (by decide) (by decide)
  have e69 : ¬ (f 9 = f 31 ∧ f 31 = f 53) :=
    hf 9 (by decide) 31 (by decide) (by decide) (by decide)
  have e71 : ¬ (f 9 = f 34 ∧ f 34 = f 59) :=
    hf 9 (by decide) 34 (by decide) (by decide) (by decide)
  have e72 : ¬ (f 9 = f 53 ∧ f 53 = f 97) :=
    hf 9 (by decide) 53 (by decide) (by decide) (by decide)
  have e74 : ¬ (f 9 = f 58 ∧ f 58 = f 107) :=
    hf 9 (by decide) 58 (by decide) (by decide) (by decide)
  have e76 : ¬ (f 9 = f 60 ∧ f 60 = f 111) :=
    hf 9 (by decide) 60 (by decide) (by decide) (by decide)
  have e77 : ¬ (f 9 = f 64 ∧ f 64 = f 119) :=
    hf 9 (by decide) 64 (by decide) (by decide) (by decide)
  have e104 : ¬ (f 20 = f 56 ∧ f 56 = f 92) :=
    hf 20 (by decide) 56 (by decide) (by decide) (by decide)
  have e122 : ¬ (f 27 = f 64 ∧ f 64 = f 101) :=
    hf 27 (by decide) 64 (by decide) (by decide) (by decide)
  have e124 : ¬ (f 28 = f 31 ∧ f 31 = f 34) :=
    hf 28 (by decide) 31 (by decide) (by decide) (by decide)
  have e135 : ¬ (f 31 = f 64 ∧ f 64 = f 97) :=
    hf 31 (by decide) 64 (by decide) (by decide) (by decide)
  have e145 : ¬ (f 34 = f 49 ∧ f 49 = f 64) :=
    hf 34 (by decide) 49 (by decide) (by decide) (by decide)
  have e155 : ¬ (f 53 = f 56 ∧ f 56 = f 59) :=
    hf 53 (by decide) 56 (by decide) (by decide) (by decide)
  have e158 : ¬ (f 56 = f 60 ∧ f 60 = f 64) :=
    hf 56 (by decide) 60 (by decide) (by decide) (by decide)
  rcases colors2 (f 9) with h1 | h2
  ·
    have h3 : f 119 = 1 := (colors2 _).resolve_left (forbid2 e77 h1 h0)
    rcases colors2 (f 60) with h4 | h5
    ·
      have h6 : f 111 = 1 := (colors2 _).resolve_left (forbid2 e76 h1 h4)
      have h7 : f 56 = 1 := (colors2 _).resolve_left (forbid0 e158 h4 h0)
      have h8 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e10 h7 h6)
      have h9 : f 5 = 1 := (colors2 _).resolve_left (forbid1 e2 h8 h1)
      have h12 : f 107 = 0 := (colors2 _).resolve_right (forbid2 e43 h9 h7)
      have h13 : f 58 = 0 := (colors2 _).resolve_right (forbid1 e44 h9 h6)
      exact e74 ⟨h1.trans h13.symm, h13.trans h12.symm⟩
    ·
      have h16 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e11 h5 h3)
      have h17 : f 5 = 1 := (colors2 _).resolve_left (forbid1 e2 h16 h1)
      have h18 : f 17 = 1 := (colors2 _).resolve_left (forbid2 e3 h16 h1)
      have h19 : f 29 = 0 := (colors2 _).resolve_right (forbid2 e36 h17 h18)
      have h20 : f 49 = 1 := (colors2 _).resolve_left (forbid2 e68 h1 h19)
      have h22 : f 27 = 0 := (colors2 _).resolve_right (forbid1 e39 h17 h20)
      have h27 : f 53 = 1 := (colors2 _).resolve_left (forbid2 e6 h16 h22)
      have h31 : f 101 = 1 := (colors2 _).resolve_left (forbid2 e122 h22 h0)
      exact e42 ⟨h17.trans h27.symm, h27.trans h31.symm⟩
  ·
    rcases colors2 (f 31) with h38 | h39
    ·
      have h40 : f 97 = 1 := (colors2 _).resolve_left (forbid2 e135 h38 h0)
      have h41 : f 53 = 0 := (colors2 _).resolve_right (forbid1 e72 h2 h40)
      rcases colors2 (f 5) with h42 | h43
      ·
        have h44 : f 18 = 1 := (colors2 _).resolve_left (forbid1 e37 h42 h38)
        have h45 : f 29 = 1 := (colors2 _).resolve_left (forbid1 e40 h42 h41)
        have h48 : f 27 = 0 := (colors2 _).resolve_right (forbid2 e66 h2 h44)
        have h49 : f 49 = 0 := (colors2 _).resolve_right (forbid2 e68 h2 h45)
        exact e39 ⟨h42.trans h48.symm, h48.trans h49.symm⟩
      ·
        have h56 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e2 h43 h2)
        have h57 : f 16 = 1 := (colors2 _).resolve_left (forbid1 e4 h56 h38)
        have h58 : f 27 = 1 := (colors2 _).resolve_left (forbid1 e6 h56 h41)
        exact e35 ⟨h43.trans h57.symm, h57.trans h58.symm⟩
    ·
      have h60 : f 20 = 0 := (colors2 _).resolve_right (forbid1 e67 h2 h39)
      have h61 : f 53 = 0 := (colors2 _).resolve_right (forbid2 e69 h2 h39)
      rcases colors2 (f 34) with h63 | h64
      ·
        have h65 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e48 h60 h63)
        have h67 : f 49 = 1 := (colors2 _).resolve_left (forbid1 e145 h63 h0)
        have h71 : f 56 = 0 := (colors2 _).resolve_right (forbid2 e49 h65 h39)
        have h72 : f 92 = 0 := (colors2 _).resolve_right (forbid2 e52 h65 h67)
        exact e104 ⟨h60.trans h71.symm, h71.trans h72.symm⟩
      ·
        have h87 : f 59 = 0 := (colors2 _).resolve_right (forbid2 e71 h2 h64)
        have h88 : f 28 = 0 := (colors2 _).resolve_right (forbid0 e124 h39 h64)
        have h89 : f 56 = 1 := (colors2 _).resolve_left (forbid1 e155 h61 h87)
        have h90 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e29 h88 h61)
        have h93 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e49 h39 h89)
        have h94 : f 17 = 0 := (colors2 _).resolve_right (forbid1 e28 h90 h39)
        exact e47 ⟨h93.trans h94.symm, h94.trans h88.symm⟩

theorem chromatic125 : Exact support125 3 :=
  exact_succ (k := 2) upper125 lower125
theorem first_class_size125 : (support125.filter (fun x => coloring125 x = 0)).card = 25 := by decide

#print axioms chromatic125
#print axioms first_class_size125

def support126 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 16, 17, 19, 20, 21, 26, 27, 29, 30, 32, 33, 34, 37, 50, 56, 58, 59, 61, 62, 64, 66, 69, 72, 73, 76, 77, 78, 87, 97, 99, 102, 103, 104, 108, 110, 111, 113, 114, 115, 119, 121, 122, 124, 125, 126] : List ℕ).toFinset

def coloring126 (x : ℕ) : Fin 3 :=
  if (0x1006408a00005225200000004c320066 : ℕ).testBit x then 0 else
  if (0x4880140008020004000000620090500 : ℕ).testBit x then 1 else 2

theorem upper126 : Colorable support126 3 :=
  Or.inr ⟨coloring126, by decide⟩

theorem lower126 : ¬ Colorable support126 2 := by
  apply noTwo_of_fixed 66 (by decide)
  intro f hf h0
  have e5 : ¬ (f 1 = f 17 ∧ f 17 = f 33) :=
    hf 1 (by decide) 17 (by decide) (by decide) (by decide)
  have e11 : ¬ (f 1 = f 58 ∧ f 58 = f 115) :=
    hf 1 (by decide) 58 (by decide) (by decide) (by decide)
  have e13 : ¬ (f 2 = f 5 ∧ f 5 = f 8) :=
    hf 2 (by decide) 5 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 2 = f 16 ∧ f 16 = f 30) :=
    hf 2 (by decide) 16 (by decide) (by decide) (by decide)
  have e20 : ¬ (f 2 = f 30 ∧ f 30 = f 58) :=
    hf 2 (by decide) 30 (by decide) (by decide) (by decide)
  have e23 : ¬ (f 2 = f 34 ∧ f 34 = f 66) :=
    hf 2 (by decide) 34 (by decide) (by decide) (by decide)
  have e24 : ¬ (f 2 = f 37 ∧ f 37 = f 72) :=
    hf 2 (by decide) 37 (by decide) (by decide) (by decide)
  have e26 : ¬ (f 2 = f 58 ∧ f 58 = f 114) :=
    hf 2 (by decide) 58 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 5 = f 21 ∧ f 21 = f 37) :=
    hf 5 (by decide) 21 (by decide) (by decide) (by decide)
  have e66 : ¬ (f 8 = f 33 ∧ f 33 = f 58) :=
    hf 8 (by decide) 33 (by decide) (by decide) (by decide)
  have e67 : ¬ (f 8 = f 37 ∧ f 37 = f 66) :=
    hf 8 (by decide) 37 (by decide) (by decide) (by decide)
  have e81 : ¬ (f 10 = f 21 ∧ f 21 = f 32) :=
    hf 10 (by decide) 21 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 10 = f 34 ∧ f 34 = f 58) :=
    hf 10 (by decide) 34 (by decide) (by decide) (by decide)
  have e92 : ¬ (f 16 = f 37 ∧ f 37 = f 58) :=
    hf 16 (by decide) 37 (by decide) (by decide) (by decide)
  have e98 : ¬ (f 17 = f 58 ∧ f 58 = f 99) :=
    hf 17 (by decide) 58 (by decide) (by decide) (by decide)
  have e100 : ¬ (f 17 = f 66 ∧ f 66 = f 115) :=
    hf 17 (by decide) 66 (by decide) (by decide) (by decide)
  have e140 : ¬ (f 30 = f 32 ∧ f 32 = f 34) :=
    hf 30 (by decide) 32 (by decide) (by decide) (by decide)
  have e143 : ¬ (f 30 = f 72 ∧ f 72 = f 114) :=
    hf 30 (by decide) 72 (by decide) (by decide) (by decide)
  have e151 : ¬ (f 33 = f 66 ∧ f 66 = f 99) :=
    hf 33 (by decide) 66 (by decide) (by decide) (by decide)
  have e164 : ¬ (f 50 = f 56 ∧ f 56 = f 62) :=
    hf 50 (by decide) 56 (by decide) (by decide) (by decide)
  have e165 : ¬ (f 50 = f 58 ∧ f 58 = f 66) :=
    hf 50 (by decide) 58 (by decide) (by decide) (by decide)
  have e166 : ¬ (f 50 = f 61 ∧ f 61 = f 72) :=
    hf 50 (by decide) 61 (by decide) (by decide) (by decide)
  have e172 : ¬ (f 56 = f 61 ∧ f 61 = f 66) :=
    hf 56 (by decide) 61 (by decide) (by decide) (by decide)
  have e174 : ¬ (f 56 = f 66 ∧ f 66 = f 76) :=
    hf 56 (by decide) 66 (by decide) (by decide) (by decide)
  have e176 : ¬ (f 58 = f 62 ∧ f 62 = f 66) :=
    hf 58 (by decide) 62 (by decide) (by decide) (by decide)
  have e185 : ¬ (f 62 = f 69 ∧ f 69 = f 76) :=
    hf 62 (by decide) 69 (by decide) (by decide) (by decide)
  have e187 : ¬ (f 66 = f 69 ∧ f 69 = f 72) :=
    hf 66 (by decide) 69 (by decide) (by decide) (by decide)
  rcases colors2 (f 58) with h1 | h2
  ·
    have h3 : f 50 = 1 := (colors2 _).resolve_left (forbid0 e165 h1 h0)
    have h4 : f 62 = 1 := (colors2 _).resolve_left (forbid1 e176 h1 h0)
    have h5 : f 56 = 0 := (colors2 _).resolve_right (forbid1 e164 h3 h4)
    have h6 : f 61 = 1 := (colors2 _).resolve_left (forbid1 e172 h5 h0)
    have h7 : f 76 = 1 := (colors2 _).resolve_left (forbid2 e174 h5 h0)
    have h8 : f 72 = 0 := (colors2 _).resolve_right (forbid2 e166 h3 h6)
    have h10 : f 69 = 0 := (colors2 _).resolve_right (forbid1 e185 h4 h7)
    exact e187 ⟨h0.trans h10.symm, h10.trans h8.symm⟩
  ·
    rcases colors2 (f 8) with h12 | h13
    ·
      have h14 : f 37 = 1 := (colors2 _).resolve_left (forbid1 e67 h12 h0)
      have h16 : f 16 = 0 := (colors2 _).resolve_right (forbid0 e92 h14 h2)
      rcases colors2 (f 2) with h17 | h18
      ·
        have h19 : f 5 = 1 := (colors2 _).resolve_left (forbid1 e13 h17 h12)
        have h21 : f 30 = 1 := (colors2 _).resolve_left (forbid2 e16 h17 h16)
        have h22 : f 34 = 1 := (colors2 _).resolve_left (forbid1 e23 h17 h0)
        have h24 : f 21 = 0 := (colors2 _).resolve_right (forbid1 e43 h19 h14)
        have h29 : f 32 = 0 := (colors2 _).resolve_right (forbid1 e140 h21 h22)
        have h31 : f 10 = 0 := (colors2 _).resolve_right (forbid0 e84 h22 h2)
        exact e81 ⟨h31.trans h24.symm, h24.trans h29.symm⟩
      ·
        have h35 : f 30 = 0 := (colors2 _).resolve_right (forbid1 e20 h18 h2)
        have h36 : f 72 = 0 := (colors2 _).resolve_right (forbid2 e24 h18 h14)
        have h37 : f 114 = 0 := (colors2 _).resolve_right (forbid2 e26 h18 h2)
        exact e143 ⟨h35.trans h36.symm, h36.trans h37.symm⟩
    ·
      have h40 : f 33 = 0 := (colors2 _).resolve_right (forbid1 e66 h13 h2)
      have h42 : f 99 = 1 := (colors2 _).resolve_left (forbid2 e151 h40 h0)
      have h44 : f 17 = 0 := (colors2 _).resolve_right (forbid0 e98 h2 h42)
      have h47 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e5 h44 h40)
      have h50 : f 115 = 1 := (colors2 _).resolve_left (forbid2 e100 h44 h0)
      exact e11 ⟨h47.trans h2.symm, h2.trans h50.symm⟩

theorem chromatic126 : Exact support126 3 :=
  exact_succ (k := 2) upper126 lower126
theorem first_class_size126 : (support126.filter (fun x => coloring126 x = 0)).card = 24 := by decide

#print axioms chromatic126
#print axioms first_class_size126

def support127 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 18, 19, 23, 25, 29, 30, 31, 33, 34, 38, 46, 49, 51, 52, 56, 57, 59, 60, 66, 67, 68, 70, 77, 78, 82, 90, 91, 92, 95, 99, 101, 105, 106, 107, 109, 110, 114, 116, 117, 121, 123, 124, 126, 127] : List ℕ).toFinset

def coloring127 (x : ℕ) : Fin 3 :=
  if (0xd8006c28000400581802400000848066 : ℕ).testBit x then 0 else
  if (0x22400009800600402000004c2000600 : ℕ).testBit x then 1 else 2

theorem upper127 : Colorable support127 3 :=
  Or.inr ⟨coloring127, by decide⟩

theorem lower127 : ¬ Colorable support127 2 := by
  apply noTwo_of_fixed 66 (by decide)
  intro f hf h0
  have e14 : ¬ (f 2 = f 6 ∧ f 6 = f 10) :=
    hf 2 (by decide) 6 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 2 = f 31 ∧ f 31 = f 60) :=
    hf 2 (by decide) 31 (by decide) (by decide) (by decide)
  have e24 : ¬ (f 3 = f 9 ∧ f 9 = f 15) :=
    hf 3 (by decide) 9 (by decide) (by decide) (by decide)
  have e26 : ¬ (f 3 = f 30 ∧ f 30 = f 57) :=
    hf 3 (by decide) 30 (by decide) (by decide) (by decide)
  have e42 : ¬ (f 6 = f 8 ∧ f 8 = f 10) :=
    hf 6 (by decide) 8 (by decide) (by decide) (by decide)
  have e47 : ¬ (f 6 = f 38 ∧ f 38 = f 70) :=
    hf 6 (by decide) 38 (by decide) (by decide) (by decide)
  have e51 : ¬ (f 6 = f 66 ∧ f 66 = f 126) :=
    hf 6 (by decide) 66 (by decide) (by decide) (by decide)
  have e53 : ¬ (f 8 = f 19 ∧ f 19 = f 30) :=
    hf 8 (by decide) 19 (by decide) (by decide) (by decide)
  have e55 : ¬ (f 8 = f 30 ∧ f 30 = f 52) :=
    hf 8 (by decide) 30 (by decide) (by decide) (by decide)
  have e56 : ¬ (f 8 = f 34 ∧ f 34 = f 60) :=
    hf 8 (by decide) 34 (by decide) (by decide) (by decide)
  have e57 : ¬ (f 8 = f 38 ∧ f 38 = f 68) :=
    hf 8 (by decide) 38 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 8 = f 66 ∧ f 66 = f 124) :=
    hf 8 (by decide) 66 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 8 = f 67 ∧ f 67 = f 126) :=
    hf 8 (by decide) 67 (by decide) (by decide) (by decide)
  have e65 : ¬ (f 9 = f 30 ∧ f 30 = f 51) :=
    hf 9 (by decide) 30 (by decide) (by decide) (by decide)
  have e74 : ¬ (f 10 = f 31 ∧ f 31 = f 52) :=
    hf 10 (by decide) 31 (by decide) (by decide) (by decide)
  have e76 : ¬ (f 10 = f 38 ∧ f 38 = f 66) :=
    hf 10 (by decide) 38 (by decide) (by decide) (by decide)
  have e80 : ¬ (f 10 = f 67 ∧ f 67 = f 124) :=
    hf 10 (by decide) 67 (by decide) (by decide) (by decide)
  have e81 : ¬ (f 10 = f 68 ∧ f 68 = f 126) :=
    hf 10 (by decide) 68 (by decide) (by decide) (by decide)
  have e85 : ¬ (f 15 = f 46 ∧ f 46 = f 77) :=
    hf 15 (by decide) 46 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 15 = f 60 ∧ f 60 = f 105) :=
    hf 15 (by decide) 60 (by decide) (by decide) (by decide)
  have e88 : ¬ (f 15 = f 66 ∧ f 66 = f 117) :=
    hf 15 (by decide) 66 (by decide) (by decide) (by decide)
  have e94 : ¬ (f 19 = f 38 ∧ f 38 = f 57) :=
    hf 19 (by decide) 38 (by decide) (by decide) (by decide)
  have e98 : ¬ (f 19 = f 68 ∧ f 68 = f 117) :=
    hf 19 (by decide) 68 (by decide) (by decide) (by decide)
  have e117 : ¬ (f 30 = f 34 ∧ f 34 = f 38) :=
    hf 30 (by decide) 34 (by decide) (by decide) (by decide)
  have e118 : ¬ (f 30 = f 38 ∧ f 38 = f 46) :=
    hf 30 (by decide) 38 (by decide) (by decide) (by decide)
  have e119 : ¬ (f 30 = f 49 ∧ f 49 = f 68) :=
    hf 30 (by decide) 49 (by decide) (by decide) (by decide)
  have e124 : ¬ (f 30 = f 77 ∧ f 77 = f 124) :=
    hf 30 (by decide) 77 (by decide) (by decide) (by decide)
  have e137 : ¬ (f 34 = f 51 ∧ f 51 = f 68) :=
    hf 34 (by decide) 51 (by decide) (by decide) (by decide)
  have e142 : ¬ (f 38 = f 52 ∧ f 52 = f 66) :=
    hf 38 (by decide) 52 (by decide) (by decide) (by decide)
  have e153 : ¬ (f 49 = f 77 ∧ f 77 = f 105) :=
    hf 49 (by decide) 77 (by decide) (by decide) (by decide)
  have e159 : ¬ (f 52 = f 60 ∧ f 60 = f 68) :=
    hf 52 (by decide) 60 (by decide) (by decide) (by decide)
  have e175 : ¬ (f 66 = f 67 ∧ f 67 = f 68) :=
    hf 66 (by decide) 67 (by decide) (by decide) (by decide)
  have e176 : ¬ (f 66 = f 68 ∧ f 68 = f 70) :=
    hf 66 (by decide) 68 (by decide) (by decide) (by decide)
  rcases colors2 (f 68) with h1 | h2
  ·
    have h3 : f 67 = 1 := (colors2 _).resolve_left (forbid1 e175 h0 h1)
    have h4 : f 70 = 1 := (colors2 _).resolve_left (forbid2 e176 h0 h1)
    rcases colors2 (f 38) with h5 | h6
    ·
      have h7 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e57 h5 h1)
      have h8 : f 10 = 1 := (colors2 _).resolve_left (forbid0 e76 h5 h0)
      have h10 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e42 h7 h8)
      have h13 : f 126 = 0 := (colors2 _).resolve_right (forbid2 e62 h7 h3)
      exact e51 ⟨h10.trans h0.symm, h0.trans h13.symm⟩
    ·
      have h21 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e47 h6 h4)
      have h24 : f 126 = 1 := (colors2 _).resolve_left (forbid2 e51 h21 h0)
      have h27 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e62 h3 h24)
      have h30 : f 10 = 1 := (colors2 _).resolve_left (forbid2 e42 h21 h27)
      have h31 : f 124 = 1 := (colors2 _).resolve_left (forbid2 e61 h27 h0)
      exact e80 ⟨h30.trans h3.symm, h3.trans h31.symm⟩
  ·
    rcases colors2 (f 38) with h34 | h35
    ·
      have h36 : f 10 = 1 := (colors2 _).resolve_left (forbid0 e76 h34 h0)
      have h37 : f 52 = 1 := (colors2 _).resolve_left (forbid1 e142 h34 h0)
      have h38 : f 31 = 0 := (colors2 _).resolve_right (forbid1 e74 h36 h37)
      have h39 : f 126 = 0 := (colors2 _).resolve_right (forbid2 e81 h36 h2)
      have h40 : f 60 = 0 := (colors2 _).resolve_right (forbid1 e159 h37 h2)
      have h41 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e18 h38 h40)
      have h43 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e51 h0 h39)
      exact e14 ⟨h41.trans h43.symm, h43.trans h36.symm⟩
    ·
      have h46 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e57 h35 h2)
      have h47 : f 124 = 1 := (colors2 _).resolve_left (forbid2 e61 h46 h0)
      rcases colors2 (f 30) with h48 | h49
      ·
        have h50 : f 19 = 1 := (colors2 _).resolve_left (forbid1 e53 h46 h48)
        have h51 : f 52 = 1 := (colors2 _).resolve_left (forbid2 e55 h46 h48)
        have h52 : f 57 = 0 := (colors2 _).resolve_right (forbid2 e94 h50 h35)
        have h53 : f 117 = 0 := (colors2 _).resolve_right (forbid2 e98 h50 h2)
        have h54 : f 60 = 0 := (colors2 _).resolve_right (forbid1 e159 h51 h2)
        have h55 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e26 h48 h52)
        have h57 : f 15 = 1 := (colors2 _).resolve_left (forbid0 e88 h0 h53)
        have h58 : f 34 = 1 := (colors2 _).resolve_left (forbid1 e56 h46 h54)
        have h60 : f 9 = 0 := (colors2 _).resolve_right (forbid1 e24 h55 h57)
        have h66 : f 51 = 0 := (colors2 _).resolve_right (forbid1 e137 h58 h2)
        exact e65 ⟨h60.trans h48.symm, h48.trans h66.symm⟩
      ·
        have h72 : f 34 = 0 := (colors2 _).resolve_right (forbid1 e117 h49 h35)
        have h73 : f 46 = 0 := (colors2 _).resolve_right (forbid2 e118 h49 h35)
        have h74 : f 49 = 0 := (colors2 _).resolve_right (forbid1 e119 h49 h2)
        have h76 : f 77 = 0 := (colors2 _).resolve_right (forbid1 e124 h49 h47)
        have h78 : f 60 = 1 := (colors2 _).resolve_left (forbid2 e56 h46 h72)
        have h81 : f 15 = 1 := (colors2 _).resolve_left (forbid0 e85 h73 h76)
        have h85 : f 105 = 1 := (colors2 _).resolve_left (forbid2 e153 h74 h76)
        exact e87 ⟨h81.trans h78.symm, h78.trans h85.symm⟩

theorem chromatic127 : Exact support127 3 :=
  exact_succ (k := 2) upper127 lower127
theorem first_class_size127 : (support127.filter (fun x => coloring127 x = 0)).card = 25 := by decide

#print axioms chromatic127
#print axioms first_class_size127

def support128 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 16, 17, 19, 26, 27, 29, 31, 32, 34, 40, 44, 50, 51, 54, 55, 56, 58, 59, 66, 67, 69, 70, 72, 79, 92, 93, 95, 96, 97, 101, 102, 108, 110, 112, 113, 115, 116, 117, 121, 123, 124, 126, 127, 128] : List ℕ).toFinset

def coloring128 (x : ℕ) : Fin 3 :=
  if (0x18a30502100000008008c110580090528 : ℕ).testBit x then 0 else
  if (0x10000040b0008160040000002c028244 : ℕ).testBit x then 1 else 2

theorem upper128 : Colorable support128 3 :=
  Or.inr ⟨coloring128, by decide⟩

theorem lower128 : ¬ Colorable support128 2 := by
  apply noTwo_of_fixed 66 (by decide)
  intro f hf h0
  have e3 : ¬ (f 1 = f 8 ∧ f 8 = f 15) :=
    hf 1 (by decide) 8 (by decide) (by decide) (by decide)
  have e10 : ¬ (f 1 = f 40 ∧ f 40 = f 79) :=
    hf 1 (by decide) 40 (by decide) (by decide) (by decide)
  have e11 : ¬ (f 1 = f 51 ∧ f 51 = f 101) :=
    hf 1 (by decide) 51 (by decide) (by decide) (by decide)
  have e53 : ¬ (f 6 = f 66 ∧ f 66 = f 126) :=
    hf 6 (by decide) 66 (by decide) (by decide) (by decide)
  have e54 : ¬ (f 6 = f 67 ∧ f 67 = f 128) :=
    hf 6 (by decide) 67 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 8 = f 40 ∧ f 40 = f 72) :=
    hf 8 (by decide) 40 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 8 = f 50 ∧ f 50 = f 92) :=
    hf 8 (by decide) 50 (by decide) (by decide) (by decide)
  have e64 : ¬ (f 8 = f 58 ∧ f 58 = f 108) :=
    hf 8 (by decide) 58 (by decide) (by decide) (by decide)
  have e66 : ¬ (f 8 = f 66 ∧ f 66 = f 124) :=
    hf 8 (by decide) 66 (by decide) (by decide) (by decide)
  have e77 : ¬ (f 10 = f 34 ∧ f 34 = f 58) :=
    hf 10 (by decide) 34 (by decide) (by decide) (by decide)
  have e82 : ¬ (f 10 = f 67 ∧ f 67 = f 124) :=
    hf 10 (by decide) 67 (by decide) (by decide) (by decide)
  have e89 : ¬ (f 15 = f 58 ∧ f 58 = f 101) :=
    hf 15 (by decide) 58 (by decide) (by decide) (by decide)
  have e116 : ¬ (f 26 = f 59 ∧ f 59 = f 92) :=
    hf 26 (by decide) 59 (by decide) (by decide) (by decide)
  have e118 : ¬ (f 26 = f 69 ∧ f 69 = f 112) :=
    hf 26 (by decide) 69 (by decide) (by decide) (by decide)
  have e137 : ¬ (f 34 = f 44 ∧ f 44 = f 54) :=
    hf 34 (by decide) 44 (by decide) (by decide) (by decide)
  have e138 : ¬ (f 34 = f 50 ∧ f 50 = f 66) :=
    hf 34 (by decide) 50 (by decide) (by decide) (by decide)
  have e140 : ¬ (f 34 = f 79 ∧ f 79 = f 124) :=
    hf 34 (by decide) 79 (by decide) (by decide) (by decide)
  have e143 : ¬ (f 40 = f 66 ∧ f 66 = f 92) :=
    hf 40 (by decide) 66 (by decide) (by decide) (by decide)
  have e145 : ¬ (f 44 = f 51 ∧ f 51 = f 58) :=
    hf 44 (by decide) 51 (by decide) (by decide) (by decide)
  have e149 : ¬ (f 50 = f 54 ∧ f 54 = f 58) :=
    hf 50 (by decide) 54 (by decide) (by decide) (by decide)
  have e150 : ¬ (f 50 = f 58 ∧ f 58 = f 66) :=
    hf 50 (by decide) 58 (by decide) (by decide) (by decide)
  have e151 : ¬ (f 50 = f 79 ∧ f 79 = f 108) :=
    hf 50 (by decide) 79 (by decide) (by decide) (by decide)
  have e160 : ¬ (f 58 = f 92 ∧ f 92 = f 126) :=
    hf 58 (by decide) 92 (by decide) (by decide) (by decide)
  have e162 : ¬ (f 59 = f 69 ∧ f 69 = f 79) :=
    hf 59 (by decide) 69 (by decide) (by decide) (by decide)
  have e164 : ¬ (f 66 = f 69 ∧ f 69 = f 72) :=
    hf 66 (by decide) 69 (by decide) (by decide) (by decide)
  have e165 : ¬ (f 66 = f 79 ∧ f 79 = f 92) :=
    hf 66 (by decide) 79 (by decide) (by decide) (by decide)
  have e168 : ¬ (f 66 = f 97 ∧ f 97 = f 128) :=
    hf 66 (by decide) 97 (by decide) (by decide) (by decide)
  have e172 : ¬ (f 69 = f 92 ∧ f 92 = f 115) :=
    hf 69 (by decide) 92 (by decide) (by decide) (by decide)
  have e178 : ¬ (f 72 = f 92 ∧ f 92 = f 112) :=
    hf 72 (by decide) 92 (by decide) (by decide) (by decide)
  have e182 : ¬ (f 92 = f 97 ∧ f 97 = f 102) :=
    hf 92 (by decide) 97 (by decide) (by decide) (by decide)
  have e184 : ¬ (f 92 = f 102 ∧ f 102 = f 112) :=
    hf 92 (by decide) 102 (by decide) (by decide) (by decide)
  have e185 : ¬ (f 92 = f 108 ∧ f 108 = f 124) :=
    hf 92 (by decide) 108 (by decide) (by decide) (by decide)
  have e186 : ¬ (f 92 = f 110 ∧ f 110 = f 128) :=
    hf 92 (by decide) 110 (by decide) (by decide) (by decide)
  have e193 : ¬ (f 96 = f 102 ∧ f 102 = f 108) :=
    hf 96 (by decide) 102 (by decide) (by decide) (by decide)
  have e194 : ¬ (f 96 = f 110 ∧ f 110 = f 124) :=
    hf 96 (by decide) 110 (by decide) (by decide) (by decide)
  have e195 : ¬ (f 96 = f 112 ∧ f 112 = f 128) :=
    hf 96 (by decide) 112 (by decide) (by decide) (by decide)
  have e201 : ¬ (f 102 = f 115 ∧ f 115 = f 128) :=
    hf 102 (by decide) 115 (by decide) (by decide) (by decide)
  have e202 : ¬ (f 108 = f 110 ∧ f 110 = f 112) :=
    hf 108 (by decide) 110 (by decide) (by decide) (by decide)
  have e214 : ¬ (f 124 = f 126 ∧ f 126 = f 128) :=
    hf 124 (by decide) 126 (by decide) (by decide) (by decide)
  rcases colors2 (f 92) with h1 | h2
  ·
    have h3 : f 40 = 1 := (colors2 _).resolve_left (forbid0 e143 h0 h1)
    have h4 : f 79 = 1 := (colors2 _).resolve_left (forbid1 e165 h0 h1)
    have h5 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e10 h3 h4)
    rcases colors2 (f 8) with h6 | h7
    ·
      have h8 : f 15 = 1 := (colors2 _).resolve_left (forbid2 e3 h5 h6)
      have h9 : f 50 = 1 := (colors2 _).resolve_left (forbid1 e62 h6 h1)
      have h10 : f 124 = 1 := (colors2 _).resolve_left (forbid2 e66 h6 h0)
      have h11 : f 108 = 0 := (colors2 _).resolve_right (forbid2 e151 h9 h4)
      have h12 : f 34 = 0 := (colors2 _).resolve_right (forbid0 e140 h4 h10)
      have h13 : f 58 = 1 := (colors2 _).resolve_left (forbid1 e64 h6 h11)
      have h16 : f 101 = 0 := (colors2 _).resolve_right (forbid2 e89 h8 h13)
      have h17 : f 54 = 0 := (colors2 _).resolve_right (forbid1 e149 h9 h13)
      have h21 : f 51 = 1 := (colors2 _).resolve_left (forbid1 e11 h5 h16)
      have h28 : f 44 = 1 := (colors2 _).resolve_left (forbid1 e137 h12 h17)
      exact e145 ⟨h28.trans h21.symm, h21.trans h13.symm⟩
    ·
      have h39 : f 72 = 0 := (colors2 _).resolve_right (forbid2 e61 h7 h3)
      have h40 : f 69 = 1 := (colors2 _).resolve_left (forbid1 e164 h0 h39)
      have h41 : f 112 = 1 := (colors2 _).resolve_left (forbid2 e178 h39 h1)
      have h42 : f 26 = 0 := (colors2 _).resolve_right (forbid0 e118 h40 h41)
      have h43 : f 59 = 0 := (colors2 _).resolve_right (forbid0 e162 h40 h4)
      exact e116 ⟨h42.trans h43.symm, h43.trans h1.symm⟩
  ·
    rcases colors2 (f 124) with h45 | h46
    ·
      have h47 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e66 h0 h45)
      have h49 : f 50 = 0 := (colors2 _).resolve_right (forbid1 e62 h47 h2)
      have h50 : f 34 = 1 := (colors2 _).resolve_left (forbid0 e138 h49 h0)
      have h51 : f 58 = 1 := (colors2 _).resolve_left (forbid1 e150 h49 h0)
      have h52 : f 10 = 0 := (colors2 _).resolve_right (forbid0 e77 h50 h51)
      have h54 : f 126 = 0 := (colors2 _).resolve_right (forbid2 e160 h51 h2)
      have h56 : f 67 = 1 := (colors2 _).resolve_left (forbid1 e82 h52 h45)
      have h60 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e53 h0 h54)
      have h62 : f 128 = 1 := (colors2 _).resolve_left (forbid2 e214 h45 h54)
      exact e54 ⟨h60.trans h56.symm, h56.trans h62.symm⟩
    ·
      have h71 : f 108 = 0 := (colors2 _).resolve_right (forbid1 e185 h2 h46)
      rcases colors2 (f 110) with h72 | h73
      ·
        have h74 : f 112 = 1 := (colors2 _).resolve_left (forbid2 e202 h71 h72)
        have h75 : f 72 = 0 := (colors2 _).resolve_right (forbid0 e178 h2 h74)
        have h76 : f 102 = 0 := (colors2 _).resolve_right (forbid1 e184 h2 h74)
        have h78 : f 69 = 1 := (colors2 _).resolve_left (forbid1 e164 h0 h75)
        have h79 : f 96 = 1 := (colors2 _).resolve_left (forbid0 e193 h76 h71)
        have h82 : f 115 = 0 := (colors2 _).resolve_right (forbid2 e172 h78 h2)
        have h84 : f 128 = 0 := (colors2 _).resolve_right (forbid2 e195 h79 h74)
        exact e201 ⟨h76.trans h82.symm, h82.trans h84.symm⟩
      ·
        have h93 : f 128 = 0 := (colors2 _).resolve_right (forbid2 e186 h2 h73)
        have h94 : f 96 = 0 := (colors2 _).resolve_right (forbid0 e194 h73 h46)
        have h98 : f 97 = 1 := (colors2 _).resolve_left (forbid1 e168 h0 h93)
        have h101 : f 102 = 1 := (colors2 _).resolve_left (forbid1 e193 h94 h71)
        exact e182 ⟨h2.trans h98.symm, h98.trans h101.symm⟩

theorem chromatic128 : Exact support128 3 :=
  exact_succ (k := 2) upper128 lower128
theorem first_class_size128 : (support128.filter (fun x => coloring128 x = 0)).card = 25 := by decide

#print axioms chromatic128
#print axioms first_class_size128

def support129 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 18, 19, 23, 25, 29, 30, 31, 33, 34, 38, 46, 49, 51, 52, 56, 57, 59, 60, 66, 67, 68, 70, 77, 78, 82, 90, 91, 92, 95, 99, 101, 105, 106, 107, 109, 110, 114, 116, 117, 121, 123, 124, 126, 127, 129] : List ℕ).toFinset

def coloring129 (x : ℕ) : Fin 3 :=
  if (0x290342400040440100a12004602808448 : ℕ).testBit x then 0 else
  if (0x20048200800204801000000a0040302 : ℕ).testBit x then 1 else 2

theorem upper129 : Colorable support129 3 :=
  Or.inr ⟨coloring129, by decide⟩

theorem lower129 : ¬ Colorable support129 2 := by
  apply noTwo_of_fixed 66 (by decide)
  intro f hf h0
  have e14 : ¬ (f 2 = f 6 ∧ f 6 = f 10) :=
    hf 2 (by decide) 6 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 2 = f 31 ∧ f 31 = f 60) :=
    hf 2 (by decide) 31 (by decide) (by decide) (by decide)
  have e24 : ¬ (f 3 = f 9 ∧ f 9 = f 15) :=
    hf 3 (by decide) 9 (by decide) (by decide) (by decide)
  have e26 : ¬ (f 3 = f 30 ∧ f 30 = f 57) :=
    hf 3 (by decide) 30 (by decide) (by decide) (by decide)
  have e44 : ¬ (f 6 = f 8 ∧ f 8 = f 10) :=
    hf 6 (by decide) 8 (by decide) (by decide) (by decide)
  have e49 : ¬ (f 6 = f 38 ∧ f 38 = f 70) :=
    hf 6 (by decide) 38 (by decide) (by decide) (by decide)
  have e53 : ¬ (f 6 = f 66 ∧ f 66 = f 126) :=
    hf 6 (by decide) 66 (by decide) (by decide) (by decide)
  have e55 : ¬ (f 8 = f 19 ∧ f 19 = f 30) :=
    hf 8 (by decide) 19 (by decide) (by decide) (by decide)
  have e57 : ¬ (f 8 = f 30 ∧ f 30 = f 52) :=
    hf 8 (by decide) 30 (by decide) (by decide) (by decide)
  have e58 : ¬ (f 8 = f 34 ∧ f 34 = f 60) :=
    hf 8 (by decide) 34 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 8 = f 38 ∧ f 38 = f 68) :=
    hf 8 (by decide) 38 (by decide) (by decide) (by decide)
  have e63 : ¬ (f 8 = f 66 ∧ f 66 = f 124) :=
    hf 8 (by decide) 66 (by decide) (by decide) (by decide)
  have e64 : ¬ (f 8 = f 67 ∧ f 67 = f 126) :=
    hf 8 (by decide) 67 (by decide) (by decide) (by decide)
  have e67 : ¬ (f 9 = f 30 ∧ f 30 = f 51) :=
    hf 9 (by decide) 30 (by decide) (by decide) (by decide)
  have e76 : ¬ (f 10 = f 31 ∧ f 31 = f 52) :=
    hf 10 (by decide) 31 (by decide) (by decide) (by decide)
  have e78 : ¬ (f 10 = f 38 ∧ f 38 = f 66) :=
    hf 10 (by decide) 38 (by decide) (by decide) (by decide)
  have e82 : ¬ (f 10 = f 67 ∧ f 67 = f 124) :=
    hf 10 (by decide) 67 (by decide) (by decide) (by decide)
  have e83 : ¬ (f 10 = f 68 ∧ f 68 = f 126) :=
    hf 10 (by decide) 68 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 15 = f 46 ∧ f 46 = f 77) :=
    hf 15 (by decide) 46 (by decide) (by decide) (by decide)
  have e89 : ¬ (f 15 = f 60 ∧ f 60 = f 105) :=
    hf 15 (by decide) 60 (by decide) (by decide) (by decide)
  have e90 : ¬ (f 15 = f 66 ∧ f 66 = f 117) :=
    hf 15 (by decide) 66 (by decide) (by decide) (by decide)
  have e96 : ¬ (f 19 = f 38 ∧ f 38 = f 57) :=
    hf 19 (by decide) 38 (by decide) (by decide) (by decide)
  have e100 : ¬ (f 19 = f 68 ∧ f 68 = f 117) :=
    hf 19 (by decide) 68 (by decide) (by decide) (by decide)
  have e120 : ¬ (f 30 = f 34 ∧ f 34 = f 38) :=
    hf 30 (by decide) 34 (by decide) (by decide) (by decide)
  have e121 : ¬ (f 30 = f 38 ∧ f 38 = f 46) :=
    hf 30 (by decide) 38 (by decide) (by decide) (by decide)
  have e122 : ¬ (f 30 = f 49 ∧ f 49 = f 68) :=
    hf 30 (by decide) 49 (by decide) (by decide) (by decide)
  have e127 : ¬ (f 30 = f 77 ∧ f 77 = f 124) :=
    hf 30 (by decide) 77 (by decide) (by decide) (by decide)
  have e140 : ¬ (f 34 = f 51 ∧ f 51 = f 68) :=
    hf 34 (by decide) 51 (by decide) (by decide) (by decide)
  have e145 : ¬ (f 38 = f 52 ∧ f 52 = f 66) :=
    hf 38 (by decide) 52 (by decide) (by decide) (by decide)
  have e156 : ¬ (f 49 = f 77 ∧ f 77 = f 105) :=
    hf 49 (by decide) 77 (by decide) (by decide) (by decide)
  have e163 : ¬ (f 52 = f 60 ∧ f 60 = f 68) :=
    hf 52 (by decide) 60 (by decide) (by decide) (by decide)
  have e179 : ¬ (f 66 = f 67 ∧ f 67 = f 68) :=
    hf 66 (by decide) 67 (by decide) (by decide) (by decide)
  have e180 : ¬ (f 66 = f 68 ∧ f 68 = f 70) :=
    hf 66 (by decide) 68 (by decide) (by decide) (by decide)
  rcases colors2 (f 68) with h1 | h2
  ·
    have h3 : f 67 = 1 := (colors2 _).resolve_left (forbid1 e179 h0 h1)
    have h4 : f 70 = 1 := (colors2 _).resolve_left (forbid2 e180 h0 h1)
    rcases colors2 (f 38) with h5 | h6
    ·
      have h7 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e59 h5 h1)
      have h8 : f 10 = 1 := (colors2 _).resolve_left (forbid0 e78 h5 h0)
      have h10 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e44 h7 h8)
      have h13 : f 126 = 0 := (colors2 _).resolve_right (forbid2 e64 h7 h3)
      exact e53 ⟨h10.trans h0.symm, h0.trans h13.symm⟩
    ·
      have h21 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e49 h6 h4)
      have h24 : f 126 = 1 := (colors2 _).resolve_left (forbid2 e53 h21 h0)
      have h27 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e64 h3 h24)
      have h31 : f 10 = 1 := (colors2 _).resolve_left (forbid2 e44 h21 h27)
      have h32 : f 124 = 1 := (colors2 _).resolve_left (forbid2 e63 h27 h0)
      exact e82 ⟨h31.trans h3.symm, h3.trans h32.symm⟩
  ·
    rcases colors2 (f 38) with h35 | h36
    ·
      have h37 : f 10 = 1 := (colors2 _).resolve_left (forbid0 e78 h35 h0)
      have h38 : f 52 = 1 := (colors2 _).resolve_left (forbid1 e145 h35 h0)
      have h39 : f 31 = 0 := (colors2 _).resolve_right (forbid1 e76 h37 h38)
      have h40 : f 126 = 0 := (colors2 _).resolve_right (forbid2 e83 h37 h2)
      have h41 : f 60 = 0 := (colors2 _).resolve_right (forbid1 e163 h38 h2)
      have h42 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e18 h39 h41)
      have h44 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e53 h0 h40)
      exact e14 ⟨h42.trans h44.symm, h44.trans h37.symm⟩
    ·
      have h47 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e59 h36 h2)
      have h48 : f 124 = 1 := (colors2 _).resolve_left (forbid2 e63 h47 h0)
      rcases colors2 (f 30) with h49 | h50
      ·
        have h51 : f 19 = 1 := (colors2 _).resolve_left (forbid1 e55 h47 h49)
        have h52 : f 52 = 1 := (colors2 _).resolve_left (forbid2 e57 h47 h49)
        have h53 : f 57 = 0 := (colors2 _).resolve_right (forbid2 e96 h51 h36)
        have h54 : f 117 = 0 := (colors2 _).resolve_right (forbid2 e100 h51 h2)
        have h55 : f 60 = 0 := (colors2 _).resolve_right (forbid1 e163 h52 h2)
        have h56 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e26 h49 h53)
        have h58 : f 15 = 1 := (colors2 _).resolve_left (forbid0 e90 h0 h54)
        have h59 : f 34 = 1 := (colors2 _).resolve_left (forbid1 e58 h47 h55)
        have h61 : f 9 = 0 := (colors2 _).resolve_right (forbid1 e24 h56 h58)
        have h67 : f 51 = 0 := (colors2 _).resolve_right (forbid1 e140 h59 h2)
        exact e67 ⟨h61.trans h49.symm, h49.trans h67.symm⟩
      ·
        have h73 : f 34 = 0 := (colors2 _).resolve_right (forbid1 e120 h50 h36)
        have h74 : f 46 = 0 := (colors2 _).resolve_right (forbid2 e121 h50 h36)
        have h75 : f 49 = 0 := (colors2 _).resolve_right (forbid1 e122 h50 h2)
        have h77 : f 77 = 0 := (colors2 _).resolve_right (forbid1 e127 h50 h48)
        have h79 : f 60 = 1 := (colors2 _).resolve_left (forbid2 e58 h47 h73)
        have h82 : f 15 = 1 := (colors2 _).resolve_left (forbid0 e87 h74 h77)
        have h86 : f 105 = 1 := (colors2 _).resolve_left (forbid2 e156 h75 h77)
        exact e89 ⟨h82.trans h79.symm, h79.trans h86.symm⟩

theorem chromatic129 : Exact support129 3 :=
  exact_succ (k := 2) upper129 lower129
theorem first_class_size129 : (support129.filter (fun x => coloring129 x = 0)).card = 25 := by decide

#print axioms chromatic129
#print axioms first_class_size129

def support130 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 16, 17, 18, 20, 21, 27, 28, 29, 31, 32, 34, 35, 40, 56, 57, 58, 61, 62, 63, 65, 70, 71, 73, 74, 76, 78, 88, 93, 97, 98, 99, 101, 104, 106, 109, 111, 112, 113, 119, 121, 122, 123, 126, 127, 128, 130] : List ℕ).toFinset

def coloring130 (x : ℕ) : Fin 3 :=
  if (0x18681202401000000c500010828310642 : ℕ).testBit x then 0 else
  if (0x4802050220001442020000019004000c : ℕ).testBit x then 1 else 2

theorem upper130 : Colorable support130 3 :=
  Or.inr ⟨coloring130, by decide⟩

theorem lower130 : ¬ Colorable support130 2 := by
  apply noTwo_of_fixed 65 (by decide)
  intro f hf h0
  have e1 : ¬ (f 1 = f 3 ∧ f 3 = f 5) :=
    hf 1 (by decide) 3 (by decide) (by decide) (by decide)
  have e4 : ¬ (f 1 = f 16 ∧ f 16 = f 31) :=
    hf 1 (by decide) 16 (by decide) (by decide) (by decide)
  have e5 : ¬ (f 1 = f 18 ∧ f 18 = f 35) :=
    hf 1 (by decide) 18 (by decide) (by decide) (by decide)
  have e6 : ¬ (f 1 = f 29 ∧ f 29 = f 57) :=
    hf 1 (by decide) 29 (by decide) (by decide) (by decide)
  have e8 : ¬ (f 1 = f 32 ∧ f 32 = f 63) :=
    hf 1 (by decide) 32 (by decide) (by decide) (by decide)
  have e10 : ¬ (f 1 = f 57 ∧ f 57 = f 113) :=
    hf 1 (by decide) 57 (by decide) (by decide) (by decide)
  have e14 : ¬ (f 2 = f 6 ∧ f 6 = f 10) :=
    hf 2 (by decide) 6 (by decide) (by decide) (by decide)
  have e23 : ¬ (f 2 = f 57 ∧ f 57 = f 112) :=
    hf 2 (by decide) 57 (by decide) (by decide) (by decide)
  have e27 : ¬ (f 3 = f 10 ∧ f 10 = f 17) :=
    hf 3 (by decide) 10 (by decide) (by decide) (by decide)
  have e28 : ¬ (f 3 = f 16 ∧ f 16 = f 29) :=
    hf 3 (by decide) 16 (by decide) (by decide) (by decide)
  have e29 : ¬ (f 3 = f 17 ∧ f 17 = f 31) :=
    hf 3 (by decide) 17 (by decide) (by decide) (by decide)
  have e30 : ¬ (f 3 = f 32 ∧ f 32 = f 61) :=
    hf 3 (by decide) 32 (by decide) (by decide) (by decide)
  have e31 : ¬ (f 3 = f 34 ∧ f 34 = f 65) :=
    hf 3 (by decide) 34 (by decide) (by decide) (by decide)
  have e33 : ¬ (f 3 = f 57 ∧ f 57 = f 111) :=
    hf 3 (by decide) 57 (by decide) (by decide) (by decide)
  have e35 : ¬ (f 3 = f 61 ∧ f 61 = f 119) :=
    hf 3 (by decide) 61 (by decide) (by decide) (by decide)
  have e37 : ¬ (f 3 = f 63 ∧ f 63 = f 123) :=
    hf 3 (by decide) 63 (by decide) (by decide) (by decide)
  have e38 : ¬ (f 3 = f 65 ∧ f 65 = f 127) :=
    hf 3 (by decide) 65 (by decide) (by decide) (by decide)
  have e41 : ¬ (f 5 = f 18 ∧ f 18 = f 31) :=
    hf 5 (by decide) 18 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 5 = f 31 ∧ f 31 = f 57) :=
    hf 5 (by decide) 31 (by decide) (by decide) (by decide)
  have e44 : ¬ (f 5 = f 34 ∧ f 34 = f 63) :=
    hf 5 (by decide) 34 (by decide) (by decide) (by decide)
  have e45 : ¬ (f 5 = f 35 ∧ f 35 = f 65) :=
    hf 5 (by decide) 35 (by decide) (by decide) (by decide)
  have e46 : ¬ (f 5 = f 57 ∧ f 57 = f 109) :=
    hf 5 (by decide) 57 (by decide) (by decide) (by decide)
  have e52 : ¬ (f 6 = f 20 ∧ f 20 = f 34) :=
    hf 6 (by decide) 20 (by decide) (by decide) (by decide)
  have e54 : ¬ (f 6 = f 32 ∧ f 32 = f 58) :=
    hf 6 (by decide) 32 (by decide) (by decide) (by decide)
  have e57 : ¬ (f 6 = f 56 ∧ f 56 = f 106) :=
    hf 6 (by decide) 56 (by decide) (by decide) (by decide)
  have e90 : ¬ (f 17 = f 63 ∧ f 63 = f 109) :=
    hf 17 (by decide) 63 (by decide) (by decide) (by decide)
  have e91 : ¬ (f 17 = f 65 ∧ f 65 = f 113) :=
    hf 17 (by decide) 65 (by decide) (by decide) (by decide)
  have e92 : ¬ (f 17 = f 70 ∧ f 70 = f 123) :=
    hf 17 (by decide) 70 (by decide) (by decide) (by decide)
  have e104 : ¬ (f 20 = f 63 ∧ f 63 = f 106) :=
    hf 20 (by decide) 63 (by decide) (by decide) (by decide)
  have e140 : ¬ (f 31 = f 70 ∧ f 70 = f 109) :=
    hf 31 (by decide) 70 (by decide) (by decide) (by decide)
  have e143 : ¬ (f 32 = f 65 ∧ f 65 = f 98) :=
    hf 32 (by decide) 65 (by decide) (by decide) (by decide)
  have e144 : ¬ (f 34 = f 56 ∧ f 56 = f 78) :=
    hf 34 (by decide) 56 (by decide) (by decide) (by decide)
  have e145 : ¬ (f 34 = f 61 ∧ f 61 = f 88) :=
    hf 34 (by decide) 61 (by decide) (by decide) (by decide)
  have e160 : ¬ (f 57 = f 61 ∧ f 61 = f 65) :=
    hf 57 (by decide) 61 (by decide) (by decide) (by decide)
  have e161 : ¬ (f 57 = f 65 ∧ f 65 = f 73) :=
    hf 57 (by decide) 65 (by decide) (by decide) (by decide)
  have e163 : ¬ (f 57 = f 88 ∧ f 88 = f 119) :=
    hf 57 (by decide) 88 (by decide) (by decide) (by decide)
  have e164 : ¬ (f 58 = f 73 ∧ f 73 = f 88) :=
    hf 58 (by decide) 73 (by decide) (by decide) (by decide)
  have e168 : ¬ (f 61 = f 63 ∧ f 63 = f 65) :=
    hf 61 (by decide) 63 (by decide) (by decide) (by decide)
  have e171 : ¬ (f 63 = f 88 ∧ f 88 = f 113) :=
    hf 63 (by decide) 88 (by decide) (by decide) (by decide)
  have e173 : ¬ (f 65 = f 88 ∧ f 88 = f 111) :=
    hf 65 (by decide) 88 (by decide) (by decide) (by decide)
  have e191 : ¬ (f 78 = f 88 ∧ f 88 = f 98) :=
    hf 78 (by decide) 88 (by decide) (by decide) (by decide)
  have e193 : ¬ (f 88 = f 93 ∧ f 93 = f 98) :=
    hf 88 (by decide) 93 (by decide) (by decide) (by decide)
  have e198 : ¬ (f 93 = f 106 ∧ f 106 = f 119) :=
    hf 93 (by decide) 106 (by decide) (by decide) (by decide)
  have e216 : ¬ (f 106 = f 109 ∧ f 109 = f 112) :=
    hf 106 (by decide) 109 (by decide) (by decide) (by decide)
  have e217 : ¬ (f 109 = f 111 ∧ f 111 = f 113) :=
    hf 109 (by decide) 111 (by decide) (by decide) (by decide)
  have e218 : ¬ (f 111 = f 112 ∧ f 112 = f 113) :=
    hf 111 (by decide) 112 (by decide) (by decide) (by decide)
  have e219 : ¬ (f 111 = f 119 ∧ f 119 = f 127) :=
    hf 111 (by decide) 119 (by decide) (by decide) (by decide)
  rcases colors2 (f 57) with h1 | h2
  ·
    have h3 : f 61 = 1 := (colors2 _).resolve_left (forbid1 e160 h1 h0)
    have h4 : f 73 = 1 := (colors2 _).resolve_left (forbid2 e161 h1 h0)
    rcases colors2 (f 3) with h5 | h6
    ·
      have h7 : f 34 = 1 := (colors2 _).resolve_left (forbid1 e31 h5 h0)
      have h8 : f 111 = 1 := (colors2 _).resolve_left (forbid2 e33 h5 h1)
      have h9 : f 127 = 1 := (colors2 _).resolve_left (forbid2 e38 h5 h0)
      have h10 : f 88 = 0 := (colors2 _).resolve_right (forbid2 e145 h7 h3)
      have h13 : f 119 = 0 := (colors2 _).resolve_right (forbid1 e219 h8 h9)
      exact e163 ⟨h1.trans h10.symm, h10.trans h13.symm⟩
    ·
      have h14 : f 32 = 0 := (colors2 _).resolve_right (forbid1 e30 h6 h3)
      have h15 : f 119 = 0 := (colors2 _).resolve_right (forbid2 e35 h6 h3)
      have h16 : f 98 = 1 := (colors2 _).resolve_left (forbid2 e143 h14 h0)
      have h17 : f 88 = 1 := (colors2 _).resolve_left (forbid1 e163 h1 h15)
      have h19 : f 78 = 0 := (colors2 _).resolve_right (forbid0 e191 h17 h16)
      have h20 : f 93 = 0 := (colors2 _).resolve_right (forbid1 e193 h17 h16)
      have h21 : f 34 = 0 := (colors2 _).resolve_right (forbid0 e145 h3 h17)
      have h22 : f 58 = 0 := (colors2 _).resolve_right (forbid0 e164 h4 h17)
      have h26 : f 56 = 1 := (colors2 _).resolve_left (forbid1 e144 h21 h19)
      have h31 : f 106 = 1 := (colors2 _).resolve_left (forbid1 e198 h20 h15)
      have h33 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e54 h14 h22)
      exact e57 ⟨h33.trans h26.symm, h26.trans h31.symm⟩
  ·
    rcases colors2 (f 3) with h48 | h49
    ·
      have h50 : f 34 = 1 := (colors2 _).resolve_left (forbid1 e31 h48 h0)
      rcases colors2 (f 5) with h52 | h53
      ·
        have h54 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e1 h48 h52)
        have h55 : f 35 = 1 := (colors2 _).resolve_left (forbid1 e45 h52 h0)
        have h56 : f 18 = 0 := (colors2 _).resolve_right (forbid1 e5 h54 h55)
        have h57 : f 29 = 0 := (colors2 _).resolve_right (forbid1 e6 h54 h2)
        have h59 : f 31 = 1 := (colors2 _).resolve_left (forbid2 e41 h52 h56)
        have h62 : f 16 = 1 := (colors2 _).resolve_left (forbid1 e28 h48 h57)
        exact e4 ⟨h54.trans h62.symm, h62.trans h59.symm⟩
      ·
        have h67 : f 31 = 0 := (colors2 _).resolve_right (forbid1 e43 h53 h2)
        have h68 : f 63 = 0 := (colors2 _).resolve_right (forbid2 e44 h53 h50)
        have h69 : f 109 = 0 := (colors2 _).resolve_right (forbid2 e46 h53 h2)
        have h70 : f 17 = 1 := (colors2 _).resolve_left (forbid1 e29 h48 h67)
        have h72 : f 70 = 1 := (colors2 _).resolve_left (forbid1 e140 h67 h69)
        have h73 : f 123 = 1 := (colors2 _).resolve_left (forbid2 e37 h48 h68)
        exact e92 ⟨h70.trans h72.symm, h72.trans h73.symm⟩
    ·
      have h80 : f 111 = 0 := (colors2 _).resolve_right (forbid2 e33 h49 h2)
      have h81 : f 88 = 1 := (colors2 _).resolve_left (forbid1 e173 h0 h80)
      rcases colors2 (f 113) with h84 | h85
      ·
        have h86 : f 17 = 1 := (colors2 _).resolve_left (forbid0 e91 h0 h84)
        have h87 : f 109 = 1 := (colors2 _).resolve_left (forbid0 e217 h80 h84)
        have h88 : f 112 = 1 := (colors2 _).resolve_left (forbid1 e218 h80 h84)
        have h89 : f 10 = 0 := (colors2 _).resolve_right (forbid1 e27 h49 h86)
        have h92 : f 63 = 0 := (colors2 _).resolve_right (forbid1 e90 h86 h87)
        have h94 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e46 h2 h87)
        have h96 : f 106 = 0 := (colors2 _).resolve_right (forbid0 e216 h87 h88)
        have h97 : f 2 = 0 := (colors2 _).resolve_right (forbid0 e23 h2 h88)
        have h98 : f 6 = 1 := (colors2 _).resolve_left (forbid1 e14 h97 h89)
        have h106 : f 34 = 1 := (colors2 _).resolve_left (forbid1 e44 h94 h92)
        have h108 : f 20 = 1 := (colors2 _).resolve_left (forbid0 e104 h92 h96)
        exact e52 ⟨h98.trans h108.symm, h108.trans h106.symm⟩
      ·
        have h120 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e10 h2 h85)
        have h122 : f 63 = 0 := (colors2 _).resolve_right (forbid0 e171 h81 h85)
        have h124 : f 32 = 1 := (colors2 _).resolve_left (forbid1 e8 h120 h122)
        have h129 : f 61 = 1 := (colors2 _).resolve_left (forbid0 e168 h122 h0)
        exact e30 ⟨h49.trans h124.symm, h124.trans h129.symm⟩

theorem chromatic130 : Exact support130 3 :=
  exact_succ (k := 2) upper130 lower130
theorem first_class_size130 : (support130.filter (fun x => coloring130 x = 0)).card = 25 := by decide

#print axioms chromatic130
#print axioms first_class_size130

def support131 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 16, 19, 24, 27, 29, 30, 31, 35, 36, 40, 47, 55, 57, 58, 60, 61, 62, 65, 66, 68, 72, 73, 74, 76, 77, 98, 99, 100, 102, 103, 105, 106, 111, 112, 113, 115, 116, 122, 123, 124, 126, 127, 129, 130, 131] : List ℕ).toFinset

def coloring131 (x : ℕ) : Fin 3 :=
  if (0xc580186c0000001005080811829010044 : ℕ).testBit x then 0 else
  if (0x841000040000200606000000c0088202 : ℕ).testBit x then 1 else 2

theorem upper131 : Colorable support131 3 :=
  Or.inr ⟨coloring131, by decide⟩

theorem lower131 : ¬ Colorable support131 2 := by
  apply noTwo_of_fixed 65 (by decide)
  intro f hf h0
  have e3 : ¬ (f 1 = f 8 ∧ f 8 = f 15) :=
    hf 1 (by decide) 8 (by decide) (by decide) (by decide)
  have e6 : ¬ (f 1 = f 16 ∧ f 16 = f 31) :=
    hf 1 (by decide) 16 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 1 = f 24 ∧ f 24 = f 47) :=
    hf 1 (by decide) 24 (by decide) (by decide) (by decide)
  have e8 : ¬ (f 1 = f 29 ∧ f 29 = f 57) :=
    hf 1 (by decide) 29 (by decide) (by decide) (by decide)
  have e10 : ¬ (f 1 = f 57 ∧ f 57 = f 113) :=
    hf 1 (by decide) 57 (by decide) (by decide) (by decide)
  have e11 : ¬ (f 1 = f 58 ∧ f 58 = f 115) :=
    hf 1 (by decide) 58 (by decide) (by decide) (by decide)
  have e30 : ¬ (f 3 = f 19 ∧ f 19 = f 35) :=
    hf 3 (by decide) 19 (by decide) (by decide) (by decide)
  have e35 : ¬ (f 3 = f 58 ∧ f 58 = f 113) :=
    hf 3 (by decide) 58 (by decide) (by decide) (by decide)
  have e40 : ¬ (f 5 = f 30 ∧ f 30 = f 55) :=
    hf 5 (by decide) 30 (by decide) (by decide) (by decide)
  have e41 : ¬ (f 5 = f 31 ∧ f 31 = f 57) :=
    hf 5 (by decide) 31 (by decide) (by decide) (by decide)
  have e42 : ¬ (f 5 = f 35 ∧ f 35 = f 65) :=
    hf 5 (by decide) 35 (by decide) (by decide) (by decide)
  have e57 : ¬ (f 8 = f 16 ∧ f 16 = f 24) :=
    hf 8 (by decide) 16 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 8 = f 24 ∧ f 24 = f 40) :=
    hf 8 (by decide) 24 (by decide) (by decide) (by decide)
  have e63 : ¬ (f 8 = f 57 ∧ f 57 = f 106) :=
    hf 8 (by decide) 57 (by decide) (by decide) (by decide)
  have e83 : ¬ (f 15 = f 31 ∧ f 31 = f 47) :=
    hf 15 (by decide) 31 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 15 = f 35 ∧ f 35 = f 55) :=
    hf 15 (by decide) 35 (by decide) (by decide) (by decide)
  have e86 : ¬ (f 15 = f 40 ∧ f 40 = f 65) :=
    hf 15 (by decide) 40 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 15 = f 57 ∧ f 57 = f 99) :=
    hf 15 (by decide) 57 (by decide) (by decide) (by decide)
  have e89 : ¬ (f 15 = f 65 ∧ f 65 = f 115) :=
    hf 15 (by decide) 65 (by decide) (by decide) (by decide)
  have e91 : ¬ (f 15 = f 73 ∧ f 73 = f 131) :=
    hf 15 (by decide) 73 (by decide) (by decide) (by decide)
  have e94 : ¬ (f 16 = f 61 ∧ f 61 = f 106) :=
    hf 16 (by decide) 61 (by decide) (by decide) (by decide)
  have e97 : ¬ (f 19 = f 24 ∧ f 24 = f 29) :=
    hf 19 (by decide) 24 (by decide) (by decide) (by decide)
  have e108 : ¬ (f 24 = f 61 ∧ f 61 = f 98) :=
    hf 24 (by decide) 61 (by decide) (by decide) (by decide)
  have e110 : ¬ (f 24 = f 65 ∧ f 65 = f 106) :=
    hf 24 (by decide) 65 (by decide) (by decide) (by decide)
  have e120 : ¬ (f 29 = f 30 ∧ f 30 = f 31) :=
    hf 29 (by decide) 30 (by decide) (by decide) (by decide)
  have e121 : ¬ (f 29 = f 47 ∧ f 47 = f 65) :=
    hf 29 (by decide) 47 (by decide) (by decide) (by decide)
  have e132 : ¬ (f 31 = f 65 ∧ f 65 = f 99) :=
    hf 31 (by decide) 65 (by decide) (by decide) (by decide)
  have e135 : ¬ (f 31 = f 73 ∧ f 73 = f 115) :=
    hf 31 (by decide) 73 (by decide) (by decide) (by decide)
  have e138 : ¬ (f 35 = f 74 ∧ f 74 = f 113) :=
    hf 35 (by decide) 74 (by decide) (by decide) (by decide)
  have e144 : ¬ (f 40 = f 57 ∧ f 57 = f 74) :=
    hf 40 (by decide) 57 (by decide) (by decide) (by decide)
  have e150 : ¬ (f 47 = f 73 ∧ f 73 = f 99) :=
    hf 47 (by decide) 73 (by decide) (by decide) (by decide)
  have e156 : ¬ (f 57 = f 61 ∧ f 61 = f 65) :=
    hf 57 (by decide) 61 (by decide) (by decide) (by decide)
  have e157 : ¬ (f 57 = f 65 ∧ f 65 = f 73) :=
    hf 57 (by decide) 65 (by decide) (by decide) (by decide)
  have e167 : ¬ (f 65 = f 98 ∧ f 98 = f 131) :=
    hf 65 (by decide) 98 (by decide) (by decide) (by decide)
  have e175 : ¬ (f 73 = f 98 ∧ f 98 = f 123) :=
    hf 73 (by decide) 98 (by decide) (by decide) (by decide)
  have e220 : ¬ (f 115 = f 123 ∧ f 123 = f 131) :=
    hf 115 (by decide) 123 (by decide) (by decide) (by decide)
  rcases colors2 (f 15) with h1 | h2
  ·
    have h3 : f 40 = 1 := (colors2 _).resolve_left (forbid1 e86 h1 h0)
    have h4 : f 115 = 1 := (colors2 _).resolve_left (forbid2 e89 h1 h0)
    rcases colors2 (f 57) with h5 | h6
    ·
      have h8 : f 99 = 1 := (colors2 _).resolve_left (forbid2 e87 h1 h5)
      have h10 : f 73 = 1 := (colors2 _).resolve_left (forbid2 e157 h5 h0)
      have h11 : f 47 = 0 := (colors2 _).resolve_right (forbid0 e150 h10 h8)
      have h14 : f 31 = 0 := (colors2 _).resolve_right (forbid0 e135 h10 h4)
      exact e83 ⟨h1.trans h14.symm, h14.trans h11.symm⟩
    ·
      have h16 : f 74 = 0 := (colors2 _).resolve_right (forbid2 e144 h3 h6)
      rcases colors2 (f 1) with h17 | h18
      ·
        have h19 : f 8 = 1 := (colors2 _).resolve_left (forbid1 e3 h17 h1)
        have h22 : f 24 = 0 := (colors2 _).resolve_right (forbid1 e59 h19 h3)
        have h24 : f 106 = 0 := (colors2 _).resolve_right (forbid2 e63 h19 h6)
        exact e110 ⟨h22.trans h0.symm, h0.trans h24.symm⟩
      ·
        have h28 : f 29 = 0 := (colors2 _).resolve_right (forbid1 e8 h18 h6)
        have h29 : f 113 = 0 := (colors2 _).resolve_right (forbid2 e10 h18 h6)
        have h30 : f 58 = 0 := (colors2 _).resolve_right (forbid1 e11 h18 h4)
        have h31 : f 47 = 1 := (colors2 _).resolve_left (forbid1 e121 h28 h0)
        have h32 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e35 h30 h29)
        have h33 : f 35 = 1 := (colors2 _).resolve_left (forbid0 e138 h16 h29)
        have h36 : f 24 = 0 := (colors2 _).resolve_right (forbid1 e7 h18 h31)
        have h39 : f 19 = 0 := (colors2 _).resolve_right (forbid1 e30 h32 h33)
        exact e97 ⟨h39.trans h36.symm, h36.trans h28.symm⟩
  ·
    rcases colors2 (f 57) with h49 | h50
    ·
      have h51 : f 61 = 1 := (colors2 _).resolve_left (forbid1 e156 h49 h0)
      have h52 : f 73 = 1 := (colors2 _).resolve_left (forbid2 e157 h49 h0)
      have h53 : f 131 = 0 := (colors2 _).resolve_right (forbid2 e91 h2 h52)
      have h54 : f 98 = 1 := (colors2 _).resolve_left (forbid1 e167 h0 h53)
      have h55 : f 24 = 0 := (colors2 _).resolve_right (forbid0 e108 h51 h54)
      have h56 : f 123 = 0 := (colors2 _).resolve_right (forbid2 e175 h52 h54)
      have h57 : f 106 = 1 := (colors2 _).resolve_left (forbid2 e110 h55 h0)
      have h58 : f 115 = 1 := (colors2 _).resolve_left (forbid0 e220 h56 h53)
      have h60 : f 16 = 0 := (colors2 _).resolve_right (forbid0 e94 h51 h57)
      have h64 : f 31 = 0 := (colors2 _).resolve_right (forbid0 e135 h52 h58)
      have h68 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e6 h60 h64)
      have h69 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e57 h60 h55)
      exact e3 ⟨h68.trans h69.symm, h69.trans h2.symm⟩
    ·
      have h88 : f 99 = 0 := (colors2 _).resolve_right (forbid2 e87 h2 h50)
      have h89 : f 31 = 1 := (colors2 _).resolve_left (forbid0 e132 h0 h88)
      have h90 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e41 h89 h50)
      have h91 : f 47 = 0 := (colors2 _).resolve_right (forbid2 e83 h2 h89)
      have h92 : f 35 = 1 := (colors2 _).resolve_left (forbid1 e42 h90 h0)
      have h93 : f 29 = 1 := (colors2 _).resolve_left (forbid0 e121 h91 h0)
      have h96 : f 55 = 0 := (colors2 _).resolve_right (forbid2 e84 h2 h92)
      have h100 : f 30 = 0 := (colors2 _).resolve_right (forbid1 e120 h93 h89)
      exact e40 ⟨h90.trans h100.symm, h100.trans h96.symm⟩

theorem chromatic131 : Exact support131 3 :=
  exact_succ (k := 2) upper131 lower131
theorem first_class_size131 : (support131.filter (fun x => coloring131 x = 0)).card = 25 := by decide

#print axioms chromatic131
#print axioms first_class_size131

def support132 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 16, 17, 19, 20, 21, 26, 27, 29, 30, 32, 33, 34, 51, 53, 57, 58, 60, 61, 64, 66, 69, 70, 71, 73, 74, 80, 94, 96, 97, 100, 101, 102, 104, 110, 111, 113, 114, 115, 119, 121, 122, 125, 126, 127, 129, 130, 132] : List ℕ).toFinset

def coloring132 (x : ℕ) : Fin 3 :=
  if (0x2c684411200000025062800006c300100 : ℕ).testBit x then 0 else
  if (0x28061400104c00000000300010462 : ℕ).testBit x then 1 else 2

theorem upper132 : Colorable support132 3 :=
  Or.inr ⟨coloring132, by decide⟩

theorem lower132 : ¬ Colorable support132 2 := by
  apply noTwo_of_fixed 58 (by decide)
  intro f hf h0
  have e5 : ¬ (f 1 = f 17 ∧ f 17 = f 33) :=
    hf 1 (by decide) 17 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 1 = f 27 ∧ f 27 = f 53) :=
    hf 1 (by decide) 27 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 2 = f 5 ∧ f 5 = f 8) :=
    hf 2 (by decide) 5 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 2 = f 6 ∧ f 6 = f 10) :=
    hf 2 (by decide) 6 (by decide) (by decide) (by decide)
  have e20 : ¬ (f 2 = f 30 ∧ f 30 = f 58) :=
    hf 2 (by decide) 30 (by decide) (by decide) (by decide)
  have e21 : ¬ (f 2 = f 33 ∧ f 33 = f 64) :=
    hf 2 (by decide) 33 (by decide) (by decide) (by decide)
  have e22 : ¬ (f 2 = f 34 ∧ f 34 = f 66) :=
    hf 2 (by decide) 34 (by decide) (by decide) (by decide)
  have e27 : ¬ (f 2 = f 66 ∧ f 66 = f 130) :=
    hf 2 (by decide) 66 (by decide) (by decide) (by decide)
  have e41 : ¬ (f 5 = f 19 ∧ f 19 = f 33) :=
    hf 5 (by decide) 19 (by decide) (by decide) (by decide)
  have e45 : ¬ (f 5 = f 53 ∧ f 53 = f 101) :=
    hf 5 (by decide) 53 (by decide) (by decide) (by decide)
  have e46 : ¬ (f 5 = f 58 ∧ f 58 = f 111) :=
    hf 5 (by decide) 58 (by decide) (by decide) (by decide)
  have e52 : ¬ (f 6 = f 20 ∧ f 20 = f 34) :=
    hf 6 (by decide) 20 (by decide) (by decide) (by decide)
  have e53 : ¬ (f 6 = f 32 ∧ f 32 = f 58) :=
    hf 6 (by decide) 32 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 6 = f 64 ∧ f 64 = f 122) :=
    hf 6 (by decide) 64 (by decide) (by decide) (by decide)
  have e64 : ¬ (f 8 = f 19 ∧ f 19 = f 30) :=
    hf 8 (by decide) 19 (by decide) (by decide) (by decide)
  have e67 : ¬ (f 8 = f 33 ∧ f 33 = f 58) :=
    hf 8 (by decide) 33 (by decide) (by decide) (by decide)
  have e82 : ¬ (f 10 = f 20 ∧ f 20 = f 30) :=
    hf 10 (by decide) 20 (by decide) (by decide) (by decide)
  have e84 : ¬ (f 10 = f 34 ∧ f 34 = f 58) :=
    hf 10 (by decide) 34 (by decide) (by decide) (by decide)
  have e88 : ¬ (f 10 = f 66 ∧ f 66 = f 122) :=
    hf 10 (by decide) 66 (by decide) (by decide) (by decide)
  have e101 : ¬ (f 17 = f 64 ∧ f 64 = f 111) :=
    hf 17 (by decide) 64 (by decide) (by decide) (by decide)
  have e115 : ¬ (f 20 = f 26 ∧ f 26 = f 32) :=
    hf 20 (by decide) 26 (by decide) (by decide) (by decide)
  have e118 : ¬ (f 20 = f 58 ∧ f 58 = f 96) :=
    hf 20 (by decide) 58 (by decide) (by decide) (by decide)
  have e120 : ¬ (f 20 = f 61 ∧ f 61 = f 102) :=
    hf 20 (by decide) 61 (by decide) (by decide) (by decide)
  have e121 : ¬ (f 20 = f 71 ∧ f 71 = f 122) :=
    hf 20 (by decide) 71 (by decide) (by decide) (by decide)
  have e131 : ¬ (f 26 = f 30 ∧ f 30 = f 34) :=
    hf 26 (by decide) 30 (by decide) (by decide) (by decide)
  have e134 : ¬ (f 26 = f 61 ∧ f 61 = f 96) :=
    hf 26 (by decide) 61 (by decide) (by decide) (by decide)
  have e135 : ¬ (f 26 = f 64 ∧ f 64 = f 102) :=
    hf 26 (by decide) 64 (by decide) (by decide) (by decide)
  have e137 : ¬ (f 26 = f 74 ∧ f 74 = f 122) :=
    hf 26 (by decide) 74 (by decide) (by decide) (by decide)
  have e138 : ¬ (f 27 = f 30 ∧ f 30 = f 33) :=
    hf 27 (by decide) 30 (by decide) (by decide) (by decide)
  have e139 : ¬ (f 27 = f 64 ∧ f 64 = f 101) :=
    hf 27 (by decide) 64 (by decide) (by decide) (by decide)
  have e149 : ¬ (f 30 = f 32 ∧ f 32 = f 34) :=
    hf 30 (by decide) 32 (by decide) (by decide) (by decide)
  have e150 : ¬ (f 30 = f 66 ∧ f 66 = f 102) :=
    hf 30 (by decide) 66 (by decide) (by decide) (by decide)
  have e156 : ¬ (f 32 = f 64 ∧ f 64 = f 96) :=
    hf 32 (by decide) 64 (by decide) (by decide) (by decide)
  have e176 : ¬ (f 58 = f 61 ∧ f 61 = f 64) :=
    hf 58 (by decide) 61 (by decide) (by decide) (by decide)
  have e177 : ¬ (f 58 = f 64 ∧ f 64 = f 70) :=
    hf 58 (by decide) 64 (by decide) (by decide) (by decide)
  have e185 : ¬ (f 61 = f 66 ∧ f 66 = f 71) :=
    hf 61 (by decide) 66 (by decide) (by decide) (by decide)
  have e190 : ¬ (f 66 = f 70 ∧ f 70 = f 74) :=
    hf 66 (by decide) 70 (by decide) (by decide) (by decide)
  have e199 : ¬ (f 70 = f 96 ∧ f 96 = f 122) :=
    hf 70 (by decide) 96 (by decide) (by decide) (by decide)
  have e211 : ¬ (f 74 = f 102 ∧ f 102 = f 130) :=
    hf 74 (by decide) 102 (by decide) (by decide) (by decide)
  rcases colors2 (f 64) with h1 | h2
  ·
    have h3 : f 61 = 1 := (colors2 _).resolve_left (forbid1 e176 h0 h1)
    have h4 : f 70 = 1 := (colors2 _).resolve_left (forbid2 e177 h0 h1)
    rcases colors2 (f 96) with h5 | h6
    ·
      have h7 : f 20 = 1 := (colors2 _).resolve_left (forbid0 e118 h0 h5)
      have h8 : f 32 = 1 := (colors2 _).resolve_left (forbid0 e156 h1 h5)
      have h11 : f 26 = 0 := (colors2 _).resolve_right (forbid1 e115 h7 h8)
      have h12 : f 102 = 0 := (colors2 _).resolve_right (forbid2 e120 h7 h3)
      exact e135 ⟨h11.trans h1.symm, h1.trans h12.symm⟩
    ·
      have h21 : f 26 = 0 := (colors2 _).resolve_right (forbid0 e134 h3 h6)
      have h22 : f 122 = 0 := (colors2 _).resolve_right (forbid2 e199 h4 h6)
      have h23 : f 102 = 1 := (colors2 _).resolve_left (forbid2 e135 h21 h1)
      have h24 : f 74 = 1 := (colors2 _).resolve_left (forbid1 e137 h21 h22)
      have h25 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e59 h1 h22)
      have h27 : f 130 = 0 := (colors2 _).resolve_right (forbid2 e211 h24 h23)
      have h28 : f 66 = 0 := (colors2 _).resolve_right (forbid0 e190 h4 h24)
      have h32 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e27 h28 h27)
      have h37 : f 10 = 1 := (colors2 _).resolve_left (forbid0 e88 h28 h22)
      exact e16 ⟨h32.trans h25.symm, h25.trans h37.symm⟩
  ·
    rcases colors2 (f 2) with h50 | h51
    ·
      have h52 : f 30 = 1 := (colors2 _).resolve_left (forbid1 e20 h50 h0)
      rcases colors2 (f 34) with h54 | h55
      ·
        have h56 : f 66 = 1 := (colors2 _).resolve_left (forbid2 e22 h50 h54)
        have h57 : f 10 = 1 := (colors2 _).resolve_left (forbid0 e84 h54 h0)
        have h58 : f 122 = 0 := (colors2 _).resolve_right (forbid2 e88 h57 h56)
        have h59 : f 102 = 0 := (colors2 _).resolve_right (forbid2 e150 h52 h56)
        have h60 : f 20 = 0 := (colors2 _).resolve_right (forbid1 e82 h57 h52)
        have h61 : f 71 = 1 := (colors2 _).resolve_left (forbid1 e121 h60 h58)
        have h62 : f 61 = 1 := (colors2 _).resolve_left (forbid1 e120 h60 h59)
        exact e185 ⟨h62.trans h56.symm, h56.trans h61.symm⟩
      ·
        have h71 : f 26 = 0 := (colors2 _).resolve_right (forbid0 e131 h52 h55)
        have h72 : f 32 = 0 := (colors2 _).resolve_right (forbid1 e149 h52 h55)
        have h75 : f 20 = 1 := (colors2 _).resolve_left (forbid0 e115 h71 h72)
        have h80 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e53 h72 h0)
        exact e52 ⟨h80.trans h75.symm, h75.trans h55.symm⟩
    ·
      have h84 : f 33 = 0 := (colors2 _).resolve_right (forbid1 e21 h51 h2)
      have h86 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e67 h84 h0)
      have h87 : f 5 = 0 := (colors2 _).resolve_right (forbid1 e15 h51 h86)
      have h88 : f 19 = 1 := (colors2 _).resolve_left (forbid1 e41 h87 h84)
      have h90 : f 111 = 1 := (colors2 _).resolve_left (forbid2 e46 h87 h0)
      have h91 : f 30 = 0 := (colors2 _).resolve_right (forbid2 e64 h86 h88)
      have h93 : f 17 = 0 := (colors2 _).resolve_right (forbid0 e101 h2 h90)
      have h94 : f 27 = 1 := (colors2 _).resolve_left (forbid0 e138 h91 h84)
      have h96 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e5 h93 h84)
      have h98 : f 53 = 0 := (colors2 _).resolve_right (forbid2 e7 h96 h94)
      have h99 : f 101 = 0 := (colors2 _).resolve_right (forbid2 e139 h94 h2)
      exact e45 ⟨h87.trans h98.symm, h98.trans h99.symm⟩

theorem chromatic132 : Exact support132 3 :=
  exact_succ (k := 2) upper132 lower132
theorem first_class_size132 : (support132.filter (fun x => coloring132 x = 0)).card = 25 := by decide

#print axioms chromatic132
#print axioms first_class_size132

def support133 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 16, 18, 19, 25, 27, 30, 32, 33, 34, 37, 40, 49, 51, 53, 57, 59, 60, 62, 63, 65, 67, 70, 76, 77, 78, 80, 85, 98, 101, 102, 104, 108, 109, 110, 112, 113, 115, 119, 120, 121, 123, 124, 129, 130, 132, 133] : List ℕ).toFinset

def coloring133 (x : ℕ) : Fin 3 :=
  if (0x161b080000002110005a2800000a0d8144 : ℕ).testBit x then 0 else
  if (0x25064000060028000002440000402 : ℕ).testBit x then 1 else 2

theorem upper133 : Colorable support133 3 :=
  Or.inr ⟨coloring133, by decide⟩

theorem lower133 : ¬ Colorable support133 2 := by
  apply noTwo_of_fixed 67 (by decide)
  intro f hf h0
  have e1 : ¬ (f 1 = f 3 ∧ f 3 = f 5) :=
    hf 1 (by decide) 3 (by decide) (by decide) (by decide)
  have e9 : ¬ (f 1 = f 32 ∧ f 32 = f 63) :=
    hf 1 (by decide) 32 (by decide) (by decide) (by decide)
  have e10 : ¬ (f 1 = f 33 ∧ f 33 = f 65) :=
    hf 1 (by decide) 33 (by decide) (by decide) (by decide)
  have e11 : ¬ (f 1 = f 34 ∧ f 34 = f 67) :=
    hf 1 (by decide) 34 (by decide) (by decide) (by decide)
  have e12 : ¬ (f 1 = f 51 ∧ f 51 = f 101) :=
    hf 1 (by decide) 51 (by decide) (by decide) (by decide)
  have e13 : ¬ (f 1 = f 57 ∧ f 57 = f 113) :=
    hf 1 (by decide) 57 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 1 = f 62 ∧ f 62 = f 123) :=
    hf 1 (by decide) 62 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 1 = f 65 ∧ f 65 = f 129) :=
    hf 1 (by decide) 65 (by decide) (by decide) (by decide)
  have e24 : ¬ (f 2 = f 32 ∧ f 32 = f 62) :=
    hf 2 (by decide) 32 (by decide) (by decide) (by decide)
  have e26 : ¬ (f 2 = f 53 ∧ f 53 = f 104) :=
    hf 2 (by decide) 53 (by decide) (by decide) (by decide)
  have e34 : ¬ (f 3 = f 27 ∧ f 27 = f 51) :=
    hf 3 (by decide) 27 (by decide) (by decide) (by decide)
  have e36 : ¬ (f 3 = f 33 ∧ f 33 = f 63) :=
    hf 3 (by decide) 33 (by decide) (by decide) (by decide)
  have e37 : ¬ (f 3 = f 34 ∧ f 34 = f 65) :=
    hf 3 (by decide) 34 (by decide) (by decide) (by decide)
  have e46 : ¬ (f 5 = f 27 ∧ f 27 = f 49) :=
    hf 5 (by decide) 27 (by decide) (by decide) (by decide)
  have e47 : ¬ (f 5 = f 32 ∧ f 32 = f 59) :=
    hf 5 (by decide) 32 (by decide) (by decide) (by decide)
  have e48 : ¬ (f 5 = f 34 ∧ f 34 = f 63) :=
    hf 5 (by decide) 34 (by decide) (by decide) (by decide)
  have e49 : ¬ (f 5 = f 53 ∧ f 53 = f 101) :=
    hf 5 (by decide) 53 (by decide) (by decide) (by decide)
  have e55 : ¬ (f 5 = f 67 ∧ f 67 = f 129) :=
    hf 5 (by decide) 67 (by decide) (by decide) (by decide)
  have e97 : ¬ (f 16 = f 57 ∧ f 57 = f 98) :=
    hf 16 (by decide) 57 (by decide) (by decide) (by decide)
  have e99 : ¬ (f 16 = f 60 ∧ f 60 = f 104) :=
    hf 16 (by decide) 60 (by decide) (by decide) (by decide)
  have e134 : ¬ (f 32 = f 65 ∧ f 65 = f 98) :=
    hf 32 (by decide) 65 (by decide) (by decide) (by decide)
  have e141 : ¬ (f 33 = f 67 ∧ f 67 = f 101) :=
    hf 33 (by decide) 67 (by decide) (by decide) (by decide)
  have e160 : ¬ (f 49 = f 51 ∧ f 51 = f 53) :=
    hf 49 (by decide) 51 (by decide) (by decide) (by decide)
  have e162 : ¬ (f 49 = f 57 ∧ f 57 = f 65) :=
    hf 49 (by decide) 57 (by decide) (by decide) (by decide)
  have e163 : ¬ (f 49 = f 63 ∧ f 63 = f 77) :=
    hf 49 (by decide) 63 (by decide) (by decide) (by decide)
  have e172 : ¬ (f 53 = f 60 ∧ f 60 = f 67) :=
    hf 53 (by decide) 60 (by decide) (by decide) (by decide)
  have e175 : ¬ (f 57 = f 60 ∧ f 60 = f 63) :=
    hf 57 (by decide) 60 (by decide) (by decide) (by decide)
  have e177 : ¬ (f 57 = f 67 ∧ f 67 = f 77) :=
    hf 57 (by decide) 67 (by decide) (by decide) (by decide)
  have e180 : ¬ (f 59 = f 63 ∧ f 63 = f 67) :=
    hf 59 (by decide) 63 (by decide) (by decide) (by decide)
  have e188 : ¬ (f 63 = f 65 ∧ f 65 = f 67) :=
    hf 63 (by decide) 65 (by decide) (by decide) (by decide)
  have e190 : ¬ (f 63 = f 98 ∧ f 98 = f 133) :=
    hf 63 (by decide) 98 (by decide) (by decide) (by decide)
  have e229 : ¬ (f 113 = f 123 ∧ f 123 = f 133) :=
    hf 113 (by decide) 123 (by decide) (by decide) (by decide)
  rcases colors2 (f 1) with h1 | h2
  ·
    have h3 : f 34 = 1 := (colors2 _).resolve_left (forbid1 e11 h1 h0)
    rcases colors2 (f 63) with h5 | h6
    ·
      have h7 : f 32 = 1 := (colors2 _).resolve_left (forbid1 e9 h1 h5)
      have h8 : f 59 = 1 := (colors2 _).resolve_left (forbid0 e180 h5 h0)
      have h9 : f 65 = 1 := (colors2 _).resolve_left (forbid1 e188 h5 h0)
      have h10 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e47 h7 h8)
      have h17 : f 3 = 0 := (colors2 _).resolve_right (forbid0 e37 h3 h9)
      exact e1 ⟨h1.trans h17.symm, h17.trans h10.symm⟩
    ·
      have h18 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e48 h3 h6)
      have h20 : f 3 = 1 := (colors2 _).resolve_left (forbid1 e1 h1 h18)
      have h25 : f 33 = 0 := (colors2 _).resolve_right (forbid1 e36 h20 h6)
      have h26 : f 65 = 0 := (colors2 _).resolve_right (forbid2 e37 h20 h3)
      exact e10 ⟨h1.trans h25.symm, h25.trans h26.symm⟩
  ·
    rcases colors2 (f 65) with h40 | h41
    ·
      have h42 : f 63 = 1 := (colors2 _).resolve_left (forbid0 e188 h40 h0)
      have h43 : f 32 = 0 := (colors2 _).resolve_right (forbid1 e9 h2 h42)
      have h44 : f 98 = 1 := (colors2 _).resolve_left (forbid2 e134 h43 h40)
      have h46 : f 133 = 0 := (colors2 _).resolve_right (forbid2 e190 h42 h44)
      rcases colors2 (f 57) with h47 | h48
      ·
        have h49 : f 49 = 1 := (colors2 _).resolve_left (forbid0 e162 h47 h40)
        have h51 : f 77 = 1 := (colors2 _).resolve_left (forbid2 e177 h47 h0)
        exact e163 ⟨h49.trans h42.symm, h42.trans h51.symm⟩
      ·
        have h53 : f 113 = 0 := (colors2 _).resolve_right (forbid2 e13 h2 h48)
        have h54 : f 16 = 0 := (colors2 _).resolve_right (forbid0 e97 h48 h44)
        have h56 : f 60 = 0 := (colors2 _).resolve_right (forbid1 e175 h48 h42)
        have h57 : f 123 = 1 := (colors2 _).resolve_left (forbid1 e229 h53 h46)
        have h58 : f 104 = 1 := (colors2 _).resolve_left (forbid2 e99 h54 h56)
        have h62 : f 53 = 1 := (colors2 _).resolve_left (forbid0 e172 h56 h0)
        have h63 : f 62 = 0 := (colors2 _).resolve_right (forbid1 e15 h2 h57)
        have h67 : f 2 = 0 := (colors2 _).resolve_right (forbid0 e26 h62 h58)
        exact e24 ⟨h67.trans h43.symm, h43.trans h63.symm⟩
    ·
      have h78 : f 33 = 0 := (colors2 _).resolve_right (forbid1 e10 h2 h41)
      have h79 : f 129 = 0 := (colors2 _).resolve_right (forbid2 e16 h2 h41)
      have h80 : f 101 = 1 := (colors2 _).resolve_left (forbid2 e141 h78 h0)
      have h81 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e55 h0 h79)
      have h83 : f 51 = 0 := (colors2 _).resolve_right (forbid1 e12 h2 h80)
      have h84 : f 53 = 0 := (colors2 _).resolve_right (forbid1 e49 h81 h80)
      have h86 : f 3 = 0 := (colors2 _).resolve_right (forbid1 e1 h2 h81)
      have h89 : f 27 = 1 := (colors2 _).resolve_left (forbid1 e34 h86 h83)
      have h93 : f 49 = 1 := (colors2 _).resolve_left (forbid0 e160 h83 h84)
      exact e46 ⟨h81.trans h89.symm, h89.trans h93.symm⟩

theorem chromatic133 : Exact support133 3 :=
  exact_succ (k := 2) upper133 lower133
theorem first_class_size133 : (support133.filter (fun x => coloring133 x = 0)).card = 26 := by decide

#print axioms chromatic133
#print axioms first_class_size133

def support134 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 16, 17, 19, 20, 21, 26, 27, 29, 30, 32, 33, 34, 51, 54, 58, 59, 60, 62, 63, 65, 69, 70, 71, 73, 74, 79, 80, 81, 85, 99, 101, 102, 105, 106, 107, 109, 110, 112, 116, 118, 120, 121, 127, 128, 130, 131, 133, 134] : List ℕ).toFinset

def coloring134 (x : ℕ) : Fin 3 :=
  if (0x458011682000028240d00000002c30022c : ℕ).testBit x then 0 else
  if (0x800400040002000a204400002400b0400 : ℕ).testBit x then 1 else 2

theorem upper134 : Colorable support134 3 :=
  Or.inr ⟨coloring134, by decide⟩

theorem lower134 : ¬ Colorable support134 2 := by
  apply noTwo_of_fixed 32 (by decide)
  intro f hf h0
  have e40 : ¬ (f 6 = f 8 ∧ f 8 = f 10) :=
    hf 6 (by decide) 8 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 6 = f 20 ∧ f 20 = f 34) :=
    hf 6 (by decide) 20 (by decide) (by decide) (by decide)
  have e45 : ¬ (f 6 = f 32 ∧ f 32 = f 58) :=
    hf 6 (by decide) 32 (by decide) (by decide) (by decide)
  have e54 : ¬ (f 8 = f 9 ∧ f 9 = f 10) :=
    hf 8 (by decide) 9 (by decide) (by decide) (by decide)
  have e57 : ¬ (f 8 = f 20 ∧ f 20 = f 32) :=
    hf 8 (by decide) 20 (by decide) (by decide) (by decide)
  have e58 : ¬ (f 8 = f 21 ∧ f 21 = f 34) :=
    hf 8 (by decide) 21 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 8 = f 33 ∧ f 33 = f 58) :=
    hf 8 (by decide) 33 (by decide) (by decide) (by decide)
  have e68 : ¬ (f 9 = f 21 ∧ f 21 = f 33) :=
    hf 9 (by decide) 21 (by decide) (by decide) (by decide)
  have e77 : ¬ (f 10 = f 20 ∧ f 20 = f 30) :=
    hf 10 (by decide) 20 (by decide) (by decide) (by decide)
  have e78 : ¬ (f 10 = f 21 ∧ f 21 = f 32) :=
    hf 10 (by decide) 21 (by decide) (by decide) (by decide)
  have e80 : ¬ (f 10 = f 34 ∧ f 34 = f 58) :=
    hf 10 (by decide) 34 (by decide) (by decide) (by decide)
  have e108 : ¬ (f 20 = f 26 ∧ f 26 = f 32) :=
    hf 20 (by decide) 26 (by decide) (by decide) (by decide)
  have e109 : ¬ (f 20 = f 27 ∧ f 27 = f 34) :=
    hf 20 (by decide) 27 (by decide) (by decide) (by decide)
  have e123 : ¬ (f 26 = f 30 ∧ f 30 = f 34) :=
    hf 26 (by decide) 30 (by decide) (by decide) (by decide)
  have e128 : ¬ (f 27 = f 30 ∧ f 30 = f 33) :=
    hf 27 (by decide) 30 (by decide) (by decide) (by decide)
  have e140 : ¬ (f 30 = f 32 ∧ f 32 = f 34) :=
    hf 30 (by decide) 32 (by decide) (by decide) (by decide)
  have e147 : ¬ (f 32 = f 33 ∧ f 33 = f 34) :=
    hf 32 (by decide) 33 (by decide) (by decide) (by decide)
  rcases colors2 (f 34) with h1 | h2
  ·
    have h3 : f 30 = 1 := (colors2 _).resolve_left (forbid0 e140 h0 h1)
    have h4 : f 33 = 1 := (colors2 _).resolve_left (forbid1 e147 h0 h1)
    have h5 : f 27 = 0 := (colors2 _).resolve_right (forbid0 e128 h3 h4)
    have h6 : f 20 = 1 := (colors2 _).resolve_left (forbid0 e109 h5 h1)
    have h7 : f 10 = 0 := (colors2 _).resolve_right (forbid0 e77 h6 h3)
    have h8 : f 21 = 1 := (colors2 _).resolve_left (forbid1 e78 h7 h0)
    have h10 : f 58 = 1 := (colors2 _).resolve_left (forbid2 e80 h7 h1)
    have h11 : f 9 = 0 := (colors2 _).resolve_right (forbid0 e68 h8 h4)
    have h16 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e59 h4 h10)
    exact e54 ⟨h16.trans h11.symm, h11.trans h7.symm⟩
  ·
    rcases colors2 (f 6) with h19 | h20
    ·
      have h22 : f 58 = 1 := (colors2 _).resolve_left (forbid2 e45 h19 h0)
      have h23 : f 10 = 0 := (colors2 _).resolve_right (forbid0 e80 h2 h22)
      have h25 : f 8 = 1 := (colors2 _).resolve_left (forbid1 e40 h19 h23)
      have h26 : f 21 = 1 := (colors2 _).resolve_left (forbid1 e78 h23 h0)
      exact e58 ⟨h25.trans h26.symm, h26.trans h2.symm⟩
    ·
      have h31 : f 20 = 0 := (colors2 _).resolve_right (forbid1 e43 h20 h2)
      have h33 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e57 h31 h0)
      have h34 : f 26 = 1 := (colors2 _).resolve_left (forbid1 e108 h31 h0)
      have h37 : f 10 = 0 := (colors2 _).resolve_right (forbid2 e40 h20 h33)
      have h42 : f 30 = 0 := (colors2 _).resolve_right (forbid1 e123 h34 h2)
      exact e77 ⟨h37.trans h31.symm, h31.trans h42.symm⟩

theorem chromatic134 : Exact support134 3 :=
  exact_succ (k := 2) upper134 lower134
theorem first_class_size134 : (support134.filter (fun x => coloring134 x = 0)).card = 26 := by decide

#print axioms chromatic134
#print axioms first_class_size134

def support135 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 18, 19, 20, 22, 23, 25, 29, 30, 31, 33, 34, 36, 38, 45, 55, 59, 61, 62, 63, 66, 68, 69, 74, 75, 78, 79, 83, 86, 99, 100, 101, 104, 107, 108, 109, 113, 115, 116, 118, 120, 121, 126, 128, 129, 130, 133, 134, 135] : List ℕ).toFinset

def coloring135 (x : ℕ) : Fin 3 :=
  if (0xc3410a1000004848046080000422940522 : ℕ).testBit x then 0 else
  if (0x20020001180000043088000002c0000244 : ℕ).testBit x then 1 else 2

theorem upper135 : Colorable support135 3 :=
  Or.inr ⟨coloring135, by decide⟩

theorem lower135 : ¬ Colorable support135 2 := by
  apply noTwo_of_fixed 69 (by decide)
  intro f hf h0
  have e0 : ¬ (f 1 = f 2 ∧ f 2 = f 3) :=
    hf 1 (by decide) 2 (by decide) (by decide) (by decide)
  have e1 : ¬ (f 1 = f 3 ∧ f 3 = f 5) :=
    hf 1 (by decide) 3 (by decide) (by decide) (by decide)
  have e5 : ¬ (f 1 = f 30 ∧ f 30 = f 59) :=
    hf 1 (by decide) 30 (by decide) (by decide) (by decide)
  have e6 : ¬ (f 1 = f 31 ∧ f 31 = f 61) :=
    hf 1 (by decide) 31 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 1 = f 38 ∧ f 38 = f 75) :=
    hf 1 (by decide) 38 (by decide) (by decide) (by decide)
  have e9 : ¬ (f 1 = f 61 ∧ f 61 = f 121) :=
    hf 1 (by decide) 61 (by decide) (by decide) (by decide)
  have e11 : ¬ (f 2 = f 5 ∧ f 5 = f 8) :=
    hf 2 (by decide) 5 (by decide) (by decide) (by decide)
  have e12 : ¬ (f 2 = f 6 ∧ f 6 = f 10) :=
    hf 2 (by decide) 6 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 2 = f 38 ∧ f 38 = f 74) :=
    hf 2 (by decide) 38 (by decide) (by decide) (by decide)
  have e24 : ¬ (f 3 = f 6 ∧ f 6 = f 9) :=
    hf 3 (by decide) 6 (by decide) (by decide) (by decide)
  have e27 : ¬ (f 3 = f 31 ∧ f 31 = f 59) :=
    hf 3 (by decide) 31 (by decide) (by decide) (by decide)
  have e28 : ¬ (f 3 = f 33 ∧ f 33 = f 63) :=
    hf 3 (by decide) 33 (by decide) (by decide) (by decide)
  have e29 : ¬ (f 3 = f 36 ∧ f 36 = f 69) :=
    hf 3 (by decide) 36 (by decide) (by decide) (by decide)
  have e30 : ¬ (f 3 = f 55 ∧ f 55 = f 107) :=
    hf 3 (by decide) 55 (by decide) (by decide) (by decide)
  have e33 : ¬ (f 3 = f 66 ∧ f 66 = f 129) :=
    hf 3 (by decide) 66 (by decide) (by decide) (by decide)
  have e35 : ¬ (f 3 = f 69 ∧ f 69 = f 135) :=
    hf 3 (by decide) 69 (by decide) (by decide) (by decide)
  have e37 : ¬ (f 5 = f 19 ∧ f 19 = f 33) :=
    hf 5 (by decide) 19 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 5 = f 30 ∧ f 30 = f 55) :=
    hf 5 (by decide) 30 (by decide) (by decide) (by decide)
  have e41 : ¬ (f 5 = f 34 ∧ f 34 = f 63) :=
    hf 5 (by decide) 34 (by decide) (by decide) (by decide)
  have e42 : ¬ (f 5 = f 59 ∧ f 59 = f 113) :=
    hf 5 (by decide) 59 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 5 = f 63 ∧ f 63 = f 121) :=
    hf 5 (by decide) 63 (by decide) (by decide) (by decide)
  have e44 : ¬ (f 5 = f 69 ∧ f 69 = f 133) :=
    hf 5 (by decide) 69 (by decide) (by decide) (by decide)
  have e45 : ¬ (f 6 = f 8 ∧ f 8 = f 10) :=
    hf 6 (by decide) 8 (by decide) (by decide) (by decide)
  have e49 : ¬ (f 6 = f 34 ∧ f 34 = f 62) :=
    hf 6 (by decide) 34 (by decide) (by decide) (by decide)
  have e50 : ¬ (f 6 = f 36 ∧ f 36 = f 66) :=
    hf 6 (by decide) 36 (by decide) (by decide) (by decide)
  have e51 : ¬ (f 6 = f 55 ∧ f 55 = f 104) :=
    hf 6 (by decide) 55 (by decide) (by decide) (by decide)
  have e54 : ¬ (f 6 = f 63 ∧ f 63 = f 120) :=
    hf 6 (by decide) 63 (by decide) (by decide) (by decide)
  have e68 : ¬ (f 9 = f 34 ∧ f 34 = f 59) :=
    hf 9 (by decide) 34 (by decide) (by decide) (by decide)
  have e74 : ¬ (f 9 = f 69 ∧ f 69 = f 129) :=
    hf 9 (by decide) 69 (by decide) (by decide) (by decide)
  have e81 : ¬ (f 10 = f 59 ∧ f 59 = f 108) :=
    hf 10 (by decide) 59 (by decide) (by decide) (by decide)
  have e94 : ¬ (f 19 = f 25 ∧ f 25 = f 31) :=
    hf 19 (by decide) 25 (by decide) (by decide) (by decide)
  have e95 : ¬ (f 19 = f 59 ∧ f 59 = f 99) :=
    hf 19 (by decide) 59 (by decide) (by decide) (by decide)
  have e96 : ¬ (f 19 = f 63 ∧ f 63 = f 107) :=
    hf 19 (by decide) 63 (by decide) (by decide) (by decide)
  have e97 : ¬ (f 19 = f 66 ∧ f 66 = f 113) :=
    hf 19 (by decide) 66 (by decide) (by decide) (by decide)
  have e124 : ¬ (f 25 = f 62 ∧ f 62 = f 99) :=
    hf 25 (by decide) 62 (by decide) (by decide) (by decide)
  have e126 : ¬ (f 25 = f 66 ∧ f 66 = f 107) :=
    hf 25 (by decide) 66 (by decide) (by decide) (by decide)
  have e128 : ¬ (f 25 = f 79 ∧ f 79 = f 133) :=
    hf 25 (by decide) 79 (by decide) (by decide) (by decide)
  have e136 : ¬ (f 30 = f 33 ∧ f 33 = f 36) :=
    hf 30 (by decide) 33 (by decide) (by decide) (by decide)
  have e138 : ¬ (f 30 = f 69 ∧ f 69 = f 108) :=
    hf 30 (by decide) 69 (by decide) (by decide) (by decide)
  have e140 : ¬ (f 30 = f 75 ∧ f 75 = f 120) :=
    hf 30 (by decide) 75 (by decide) (by decide) (by decide)
  have e145 : ¬ (f 31 = f 55 ∧ f 55 = f 79) :=
    hf 31 (by decide) 55 (by decide) (by decide) (by decide)
  have e149 : ¬ (f 33 = f 66 ∧ f 66 = f 99) :=
    hf 33 (by decide) 66 (by decide) (by decide) (by decide)
  have e153 : ¬ (f 34 = f 69 ∧ f 69 = f 104) :=
    hf 34 (by decide) 69 (by decide) (by decide) (by decide)
  have e155 : ¬ (f 36 = f 55 ∧ f 55 = f 74) :=
    hf 36 (by decide) 55 (by decide) (by decide) (by decide)
  have e169 : ¬ (f 55 = f 59 ∧ f 59 = f 63) :=
    hf 55 (by decide) 59 (by decide) (by decide) (by decide)
  have e170 : ¬ (f 55 = f 62 ∧ f 62 = f 69) :=
    hf 55 (by decide) 62 (by decide) (by decide) (by decide)
  have e171 : ¬ (f 55 = f 69 ∧ f 69 = f 83) :=
    hf 55 (by decide) 69 (by decide) (by decide) (by decide)
  have e173 : ¬ (f 59 = f 61 ∧ f 61 = f 63) :=
    hf 59 (by decide) 61 (by decide) (by decide) (by decide)
  have e174 : ¬ (f 59 = f 69 ∧ f 69 = f 79) :=
    hf 59 (by decide) 69 (by decide) (by decide) (by decide)
  have e178 : ¬ (f 61 = f 62 ∧ f 62 = f 63) :=
    hf 61 (by decide) 62 (by decide) (by decide) (by decide)
  have e182 : ¬ (f 62 = f 83 ∧ f 83 = f 104) :=
    hf 62 (by decide) 83 (by decide) (by decide) (by decide)
  have e183 : ¬ (f 63 = f 66 ∧ f 66 = f 69) :=
    hf 63 (by decide) 66 (by decide) (by decide) (by decide)
  have e184 : ¬ (f 63 = f 69 ∧ f 69 = f 75) :=
    hf 63 (by decide) 69 (by decide) (by decide) (by decide)
  have e193 : ¬ (f 69 = f 99 ∧ f 99 = f 129) :=
    hf 69 (by decide) 99 (by decide) (by decide) (by decide)
  have e204 : ¬ (f 79 = f 107 ∧ f 107 = f 135) :=
    hf 79 (by decide) 107 (by decide) (by decide) (by decide)
  rcases colors2 (f 63) with h1 | h2
  ·
    have h3 : f 66 = 1 := (colors2 _).resolve_left (forbid1 e183 h1 h0)
    have h4 : f 75 = 1 := (colors2 _).resolve_left (forbid2 e184 h1 h0)
    rcases colors2 (f 3) with h5 | h6
    ·
      have h7 : f 33 = 1 := (colors2 _).resolve_left (forbid1 e28 h5 h1)
      have h8 : f 36 = 1 := (colors2 _).resolve_left (forbid1 e29 h5 h0)
      have h10 : f 30 = 0 := (colors2 _).resolve_right (forbid0 e136 h7 h8)
      have h12 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e50 h8 h3)
      have h14 : f 108 = 1 := (colors2 _).resolve_left (forbid2 e138 h10 h0)
      have h16 : f 9 = 1 := (colors2 _).resolve_left (forbid2 e24 h5 h12)
      rcases colors2 (f 59) with h20 | h21
      ·
        have h22 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e5 h10 h20)
        have h23 : f 31 = 1 := (colors2 _).resolve_left (forbid1 e27 h5 h20)
        have h27 : f 61 = 1 := (colors2 _).resolve_left (forbid1 e173 h20 h1)
        exact e6 ⟨h22.trans h23.symm, h23.trans h27.symm⟩
      ·
        have h31 : f 34 = 0 := (colors2 _).resolve_right (forbid1 e68 h16 h21)
        have h33 : f 10 = 0 := (colors2 _).resolve_right (forbid0 e81 h21 h14)
        have h35 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e41 h31 h1)
        have h44 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e12 h12 h33)
        have h45 : f 8 = 1 := (colors2 _).resolve_left (forbid1 e45 h12 h33)
        exact e11 ⟨h44.trans h35.symm, h35.trans h45.symm⟩
    ·
      have h51 : f 129 = 0 := (colors2 _).resolve_right (forbid2 e33 h6 h3)
      have h52 : f 9 = 1 := (colors2 _).resolve_left (forbid0 e74 h0 h51)
      have h53 : f 99 = 1 := (colors2 _).resolve_left (forbid1 e193 h0 h51)
      have h54 : f 6 = 0 := (colors2 _).resolve_right (forbid1 e24 h6 h52)
      have h55 : f 33 = 0 := (colors2 _).resolve_right (forbid0 e149 h3 h53)
      have h56 : f 120 = 1 := (colors2 _).resolve_left (forbid2 e54 h54 h1)
      have h57 : f 30 = 0 := (colors2 _).resolve_right (forbid0 e140 h4 h56)
      have h60 : f 36 = 1 := (colors2 _).resolve_left (forbid2 e136 h57 h55)
      rcases colors2 (f 59) with h63 | h64
      ·
        have h65 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e5 h57 h63)
        have h66 : f 55 = 1 := (colors2 _).resolve_left (forbid0 e169 h63 h1)
        have h69 : f 2 = 0 := (colors2 _).resolve_right (forbid1 e0 h65 h6)
        have h72 : f 38 = 0 := (colors2 _).resolve_right (forbid1 e7 h65 h4)
        have h78 : f 74 = 0 := (colors2 _).resolve_right (forbid2 e155 h60 h66)
        exact e18 ⟨h69.trans h72.symm, h72.trans h78.symm⟩
      ·
        have h88 : f 31 = 0 := (colors2 _).resolve_right (forbid1 e27 h6 h64)
        have h90 : f 34 = 0 := (colors2 _).resolve_right (forbid1 e68 h52 h64)
        have h94 : f 19 = 0 := (colors2 _).resolve_right (forbid0 e95 h64 h53)
        have h96 : f 25 = 1 := (colors2 _).resolve_left (forbid1 e94 h94 h88)
        have h107 : f 62 = 1 := (colors2 _).resolve_left (forbid2 e49 h54 h90)
        exact e124 ⟨h96.trans h107.symm, h107.trans h53.symm⟩
  ·
    rcases colors2 (f 59) with h119 | h120
    ·
      have h121 : f 79 = 1 := (colors2 _).resolve_left (forbid2 e174 h119 h0)
      rcases colors2 (f 3) with h122 | h123
      ·
        have h124 : f 31 = 1 := (colors2 _).resolve_left (forbid1 e27 h122 h119)
        have h127 : f 135 = 1 := (colors2 _).resolve_left (forbid2 e35 h122 h0)
        have h128 : f 55 = 0 := (colors2 _).resolve_right (forbid1 e145 h124 h121)
        have h133 : f 107 = 0 := (colors2 _).resolve_right (forbid1 e204 h121 h127)
        exact e30 ⟨h122.trans h128.symm, h128.trans h133.symm⟩
      ·
        have h135 : f 33 = 0 := (colors2 _).resolve_right (forbid1 e28 h123 h2)
        rcases colors2 (f 5) with h136 | h137
        ·
          have h138 : f 19 = 1 := (colors2 _).resolve_left (forbid1 e37 h136 h135)
          have h140 : f 113 = 1 := (colors2 _).resolve_left (forbid2 e42 h136 h119)
          have h141 : f 133 = 1 := (colors2 _).resolve_left (forbid2 e44 h136 h0)
          have h142 : f 107 = 0 := (colors2 _).resolve_right (forbid2 e96 h138 h2)
          have h143 : f 66 = 0 := (colors2 _).resolve_right (forbid1 e97 h138 h140)
          have h148 : f 25 = 0 := (colors2 _).resolve_right (forbid0 e128 h121 h141)
          exact e126 ⟨h148.trans h143.symm, h143.trans h142.symm⟩
        ·
          have h149 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e1 h123 h137)
          have h151 : f 121 = 0 := (colors2 _).resolve_right (forbid2 e43 h137 h2)
          have h152 : f 30 = 1 := (colors2 _).resolve_left (forbid1 e5 h149 h119)
          have h153 : f 61 = 1 := (colors2 _).resolve_left (forbid1 e9 h149 h151)
          have h156 : f 55 = 0 := (colors2 _).resolve_right (forbid2 e39 h137 h152)
          have h160 : f 62 = 0 := (colors2 _).resolve_right (forbid1 e178 h153 h2)
          exact e170 ⟨h156.trans h160.symm, h160.trans h0.symm⟩
    ·
      have h167 : f 55 = 0 := (colors2 _).resolve_right (forbid0 e169 h120 h2)
      have h169 : f 62 = 1 := (colors2 _).resolve_left (forbid1 e170 h167 h0)
      have h170 : f 83 = 1 := (colors2 _).resolve_left (forbid2 e171 h167 h0)
      have h171 : f 104 = 0 := (colors2 _).resolve_right (forbid2 e182 h169 h170)
      have h173 : f 6 = 1 := (colors2 _).resolve_left (forbid0 e51 h167 h171)
      have h175 : f 34 = 1 := (colors2 _).resolve_left (forbid0 e153 h0 h171)
      exact e49 ⟨h173.trans h175.symm, h175.trans h169.symm⟩

theorem chromatic135 : Exact support135 3 :=
  exact_succ (k := 2) upper135 lower135
theorem first_class_size135 : (support135.filter (fun x => coloring135 x = 0)).card = 27 := by decide

#print axioms chromatic135
#print axioms first_class_size135

def support136 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 16, 17, 19, 20, 22, 27, 29, 31, 34, 35, 36, 40, 47, 54, 55, 57, 58, 62, 64, 68, 70, 71, 72, 75, 79, 80, 84, 86, 87, 98, 99, 105, 107, 108, 109, 113, 114, 115, 119, 122, 126, 127, 128, 131, 132, 133, 135, 136] : List ℕ).toFinset

def coloring136 (x : ℕ) : Fin 3 :=
  if (0xb144061a08008000000200810ca01b0504 : ℕ).testBit x then 0 else
  if (0x80002000001089404480001008400260 : ℕ).testBit x then 1 else 2

theorem upper136 : Colorable support136 3 :=
  Or.inr ⟨coloring136, by decide⟩

theorem lower136 : ¬ Colorable support136 2 := by
  apply noTwo_of_fixed 72 (by decide)
  intro f hf h0
  have e2 : ¬ (f 1 = f 5 ∧ f 5 = f 9) :=
    hf 1 (by decide) 5 (by decide) (by decide) (by decide)
  have e14 : ¬ (f 1 = f 68 ∧ f 68 = f 135) :=
    hf 1 (by decide) 68 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 2 = f 5 ∧ f 5 = f 8) :=
    hf 2 (by decide) 5 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 2 = f 6 ∧ f 6 = f 10) :=
    hf 2 (by decide) 6 (by decide) (by decide) (by decide)
  have e20 : ¬ (f 2 = f 36 ∧ f 36 = f 70) :=
    hf 2 (by decide) 36 (by decide) (by decide) (by decide)
  have e24 : ¬ (f 2 = f 64 ∧ f 64 = f 126) :=
    hf 2 (by decide) 64 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 5 = f 40 ∧ f 40 = f 75) :=
    hf 5 (by decide) 40 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 5 = f 68 ∧ f 68 = f 131) :=
    hf 5 (by decide) 68 (by decide) (by decide) (by decide)
  have e48 : ¬ (f 6 = f 35 ∧ f 35 = f 64) :=
    hf 6 (by decide) 35 (by decide) (by decide) (by decide)
  have e52 : ¬ (f 8 = f 9 ∧ f 9 = f 10) :=
    hf 8 (by decide) 9 (by decide) (by decide) (by decide)
  have e56 : ¬ (f 8 = f 36 ∧ f 36 = f 64) :=
    hf 8 (by decide) 36 (by decide) (by decide) (by decide)
  have e57 : ¬ (f 8 = f 40 ∧ f 40 = f 72) :=
    hf 8 (by decide) 40 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 8 = f 58 ∧ f 58 = f 108) :=
    hf 8 (by decide) 58 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 8 = f 70 ∧ f 70 = f 132) :=
    hf 8 (by decide) 70 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 8 = f 72 ∧ f 72 = f 136) :=
    hf 8 (by decide) 72 (by decide) (by decide) (by decide)
  have e66 : ¬ (f 9 = f 40 ∧ f 40 = f 71) :=
    hf 9 (by decide) 40 (by decide) (by decide) (by decide)
  have e73 : ¬ (f 9 = f 70 ∧ f 70 = f 131) :=
    hf 9 (by decide) 70 (by decide) (by decide) (by decide)
  have e75 : ¬ (f 9 = f 72 ∧ f 72 = f 135) :=
    hf 9 (by decide) 72 (by decide) (by decide) (by decide)
  have e79 : ¬ (f 10 = f 36 ∧ f 36 = f 62) :=
    hf 10 (by decide) 36 (by decide) (by decide) (by decide)
  have e80 : ¬ (f 10 = f 40 ∧ f 40 = f 70) :=
    hf 10 (by decide) 40 (by decide) (by decide) (by decide)
  have e142 : ¬ (f 35 = f 55 ∧ f 55 = f 75) :=
    hf 35 (by decide) 55 (by decide) (by decide) (by decide)
  have e150 : ¬ (f 36 = f 54 ∧ f 54 = f 72) :=
    hf 36 (by decide) 54 (by decide) (by decide) (by decide)
  have e152 : ¬ (f 36 = f 72 ∧ f 72 = f 108) :=
    hf 36 (by decide) 72 (by decide) (by decide) (by decide)
  have e156 : ¬ (f 36 = f 86 ∧ f 86 = f 136) :=
    hf 36 (by decide) 86 (by decide) (by decide) (by decide)
  have e159 : ¬ (f 40 = f 55 ∧ f 55 = f 70) :=
    hf 40 (by decide) 55 (by decide) (by decide) (by decide)
  have e166 : ¬ (f 54 = f 62 ∧ f 62 = f 70) :=
    hf 54 (by decide) 62 (by decide) (by decide) (by decide)
  have e167 : ¬ (f 54 = f 70 ∧ f 70 = f 86) :=
    hf 54 (by decide) 70 (by decide) (by decide) (by decide)
  have e179 : ¬ (f 58 = f 72 ∧ f 72 = f 86) :=
    hf 58 (by decide) 72 (by decide) (by decide) (by decide)
  have e186 : ¬ (f 64 = f 75 ∧ f 75 = f 86) :=
    hf 64 (by decide) 75 (by decide) (by decide) (by decide)
  have e188 : ¬ (f 64 = f 98 ∧ f 98 = f 132) :=
    hf 64 (by decide) 98 (by decide) (by decide) (by decide)
  have e189 : ¬ (f 68 = f 70 ∧ f 70 = f 72) :=
    hf 68 (by decide) 70 (by decide) (by decide) (by decide)
  have e191 : ¬ (f 70 = f 71 ∧ f 71 = f 72) :=
    hf 70 (by decide) 71 (by decide) (by decide) (by decide)
  have e194 : ¬ (f 70 = f 98 ∧ f 98 = f 126) :=
    hf 70 (by decide) 98 (by decide) (by decide) (by decide)
  rcases colors2 (f 70) with h1 | h2
  ·
    have h3 : f 68 = 1 := (colors2 _).resolve_left (forbid0 e189 h1 h0)
    have h4 : f 71 = 1 := (colors2 _).resolve_left (forbid1 e191 h1 h0)
    rcases colors2 (f 9) with h5 | h6
    ·
      have h7 : f 131 = 1 := (colors2 _).resolve_left (forbid2 e73 h5 h1)
      have h8 : f 135 = 1 := (colors2 _).resolve_left (forbid2 e75 h5 h0)
      have h9 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e43 h3 h7)
      have h12 : f 1 = 0 := (colors2 _).resolve_right (forbid0 e14 h3 h8)
      exact e2 ⟨h12.trans h9.symm, h9.trans h5.symm⟩
    ·
      have h14 : f 40 = 0 := (colors2 _).resolve_right (forbid1 e66 h6 h4)
      have h17 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e57 h14 h0)
      have h18 : f 10 = 1 := (colors2 _).resolve_left (forbid0 e80 h14 h1)
      exact e52 ⟨h17.trans h6.symm, h6.trans h18.symm⟩
  ·
    rcases colors2 (f 36) with h22 | h23
    ·
      have h24 : f 54 = 1 := (colors2 _).resolve_left (forbid1 e150 h22 h0)
      have h25 : f 108 = 1 := (colors2 _).resolve_left (forbid2 e152 h22 h0)
      have h26 : f 62 = 0 := (colors2 _).resolve_right (forbid1 e166 h24 h2)
      have h27 : f 86 = 0 := (colors2 _).resolve_right (forbid2 e167 h24 h2)
      have h28 : f 10 = 1 := (colors2 _).resolve_left (forbid0 e79 h22 h26)
      have h30 : f 58 = 1 := (colors2 _).resolve_left (forbid0 e179 h0 h27)
      have h33 : f 40 = 0 := (colors2 _).resolve_right (forbid1 e80 h28 h2)
      have h38 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e59 h30 h25)
      exact e57 ⟨h38.trans h33.symm, h33.trans h0.symm⟩
    ·
      have h45 : f 2 = 0 := (colors2 _).resolve_right (forbid0 e20 h23 h2)
      rcases colors2 (f 8) with h46 | h47
      ·
        have h48 : f 5 = 1 := (colors2 _).resolve_left (forbid1 e15 h45 h46)
        have h49 : f 40 = 1 := (colors2 _).resolve_left (forbid1 e57 h46 h0)
        have h50 : f 136 = 1 := (colors2 _).resolve_left (forbid2 e62 h46 h0)
        have h51 : f 75 = 0 := (colors2 _).resolve_right (forbid2 e39 h48 h49)
        have h53 : f 10 = 0 := (colors2 _).resolve_right (forbid0 e80 h49 h2)
        have h54 : f 55 = 0 := (colors2 _).resolve_right (forbid1 e159 h49 h2)
        have h55 : f 86 = 0 := (colors2 _).resolve_right (forbid1 e156 h23 h50)
        have h56 : f 35 = 1 := (colors2 _).resolve_left (forbid0 e142 h54 h51)
        have h57 : f 64 = 1 := (colors2 _).resolve_left (forbid0 e186 h51 h55)
        have h60 : f 6 = 1 := (colors2 _).resolve_left (forbid1 e16 h45 h53)
        exact e48 ⟨h60.trans h56.symm, h56.trans h57.symm⟩
      ·
        have h67 : f 64 = 0 := (colors2 _).resolve_right (forbid2 e56 h47 h23)
        have h68 : f 132 = 0 := (colors2 _).resolve_right (forbid2 e61 h47 h2)
        have h71 : f 126 = 1 := (colors2 _).resolve_left (forbid2 e24 h45 h67)
        have h74 : f 98 = 1 := (colors2 _).resolve_left (forbid1 e188 h67 h68)
        exact e194 ⟨h2.trans h74.symm, h74.trans h71.symm⟩

theorem chromatic136 : Exact support136 3 :=
  exact_succ (k := 2) upper136 lower136
theorem first_class_size136 : (support136.filter (fun x => coloring136 x = 0)).card = 27 := by decide

#print axioms chromatic136
#print axioms first_class_size136

def support137 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 17, 18, 19, 27, 29, 30, 32, 33, 34, 37, 38, 40, 44, 58, 60, 62, 63, 65, 68, 69, 70, 76, 77, 79, 80, 81, 85, 104, 105, 106, 108, 109, 111, 112, 113, 119, 120, 122, 123, 124, 129, 130, 132, 133, 135, 136, 137] : List ℕ).toFinset

def coloring137 (x : ℕ) : Fin 3 :=
  if (0x32009819400000220504400116208088204 : ℕ).testBit x then 0 else
  if (0x9004000200000180221000000440060422 : ℕ).testBit x then 1 else 2

theorem upper137 : Colorable support137 3 :=
  Or.inr ⟨coloring137, by decide⟩

theorem lower137 : ¬ Colorable support137 2 := by
  apply noTwo_of_fixed 69 (by decide)
  intro f hf h0
  have e1 : ¬ (f 1 = f 3 ∧ f 3 = f 5) :=
    hf 1 (by decide) 3 (by decide) (by decide) (by decide)
  have e2 : ¬ (f 1 = f 5 ∧ f 5 = f 9) :=
    hf 1 (by decide) 5 (by decide) (by decide) (by decide)
  have e3 : ¬ (f 1 = f 8 ∧ f 8 = f 15) :=
    hf 1 (by decide) 8 (by decide) (by decide) (by decide)
  have e5 : ¬ (f 1 = f 10 ∧ f 10 = f 19) :=
    hf 1 (by decide) 10 (by decide) (by decide) (by decide)
  have e6 : ¬ (f 1 = f 15 ∧ f 15 = f 29) :=
    hf 1 (by decide) 15 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 1 = f 17 ∧ f 17 = f 33) :=
    hf 1 (by decide) 17 (by decide) (by decide) (by decide)
  have e8 : ¬ (f 1 = f 19 ∧ f 19 = f 37) :=
    hf 1 (by decide) 19 (by decide) (by decide) (by decide)
  have e15 : ¬ (f 1 = f 68 ∧ f 68 = f 135) :=
    hf 1 (by decide) 68 (by decide) (by decide) (by decide)
  have e16 : ¬ (f 1 = f 69 ∧ f 69 = f 137) :=
    hf 1 (by decide) 69 (by decide) (by decide) (by decide)
  have e19 : ¬ (f 2 = f 10 ∧ f 10 = f 18) :=
    hf 2 (by decide) 10 (by decide) (by decide) (by decide)
  have e26 : ¬ (f 2 = f 69 ∧ f 69 = f 136) :=
    hf 2 (by decide) 69 (by decide) (by decide) (by decide)
  have e28 : ¬ (f 3 = f 9 ∧ f 9 = f 15) :=
    hf 3 (by decide) 9 (by decide) (by decide) (by decide)
  have e38 : ¬ (f 3 = f 68 ∧ f 68 = f 133) :=
    hf 3 (by decide) 68 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 3 = f 69 ∧ f 69 = f 135) :=
    hf 3 (by decide) 69 (by decide) (by decide) (by decide)
  have e42 : ¬ (f 5 = f 17 ∧ f 17 = f 29) :=
    hf 5 (by decide) 17 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 5 = f 19 ∧ f 19 = f 33) :=
    hf 5 (by decide) 19 (by decide) (by decide) (by decide)
  have e45 : ¬ (f 5 = f 37 ∧ f 37 = f 69) :=
    hf 5 (by decide) 37 (by decide) (by decide) (by decide)
  have e47 : ¬ (f 5 = f 62 ∧ f 62 = f 119) :=
    hf 5 (by decide) 62 (by decide) (by decide) (by decide)
  have e48 : ¬ (f 5 = f 69 ∧ f 69 = f 133) :=
    hf 5 (by decide) 69 (by decide) (by decide) (by decide)
  have e49 : ¬ (f 5 = f 70 ∧ f 70 = f 135) :=
    hf 5 (by decide) 70 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 8 = f 9 ∧ f 9 = f 10) :=
    hf 8 (by decide) 9 (by decide) (by decide) (by decide)
  have e63 : ¬ (f 8 = f 19 ∧ f 19 = f 30) :=
    hf 8 (by decide) 19 (by decide) (by decide) (by decide)
  have e64 : ¬ (f 8 = f 33 ∧ f 33 = f 58) :=
    hf 8 (by decide) 33 (by decide) (by decide) (by decide)
  have e81 : ¬ (f 10 = f 40 ∧ f 40 = f 70) :=
    hf 10 (by decide) 40 (by decide) (by decide) (by decide)
  have e85 : ¬ (f 15 = f 17 ∧ f 17 = f 19) :=
    hf 15 (by decide) 17 (by decide) (by decide) (by decide)
  have e110 : ¬ (f 18 = f 77 ∧ f 77 = f 136) :=
    hf 18 (by decide) 77 (by decide) (by decide) (by decide)
  have e111 : ¬ (f 19 = f 44 ∧ f 44 = f 69) :=
    hf 19 (by decide) 44 (by decide) (by decide) (by decide)
  have e114 : ¬ (f 19 = f 69 ∧ f 69 = f 119) :=
    hf 19 (by decide) 69 (by decide) (by decide) (by decide)
  have e115 : ¬ (f 19 = f 76 ∧ f 76 = f 133) :=
    hf 19 (by decide) 76 (by decide) (by decide) (by decide)
  have e116 : ¬ (f 19 = f 77 ∧ f 77 = f 135) :=
    hf 19 (by decide) 77 (by decide) (by decide) (by decide)
  have e132 : ¬ (f 30 = f 37 ∧ f 37 = f 44) :=
    hf 30 (by decide) 37 (by decide) (by decide) (by decide)
  have e133 : ¬ (f 30 = f 44 ∧ f 44 = f 58) :=
    hf 30 (by decide) 44 (by decide) (by decide) (by decide)
  have e135 : ¬ (f 30 = f 69 ∧ f 69 = f 108) :=
    hf 30 (by decide) 69 (by decide) (by decide) (by decide)
  have e148 : ¬ (f 33 = f 69 ∧ f 69 = f 105) :=
    hf 33 (by decide) 69 (by decide) (by decide) (by decide)
  have e149 : ¬ (f 33 = f 76 ∧ f 76 = f 119) :=
    hf 33 (by decide) 76 (by decide) (by decide) (by decide)
  have e170 : ¬ (f 40 = f 85 ∧ f 85 = f 130) :=
    hf 40 (by decide) 85 (by decide) (by decide) (by decide)
  have e171 : ¬ (f 44 = f 60 ∧ f 60 = f 76) :=
    hf 44 (by decide) 60 (by decide) (by decide) (by decide)
  have e172 : ¬ (f 44 = f 62 ∧ f 62 = f 80) :=
    hf 44 (by decide) 62 (by decide) (by decide) (by decide)
  have e173 : ¬ (f 44 = f 76 ∧ f 76 = f 108) :=
    hf 44 (by decide) 76 (by decide) (by decide) (by decide)
  have e174 : ¬ (f 58 = f 60 ∧ f 60 = f 62) :=
    hf 58 (by decide) 60 (by decide) (by decide) (by decide)
  have e176 : ¬ (f 58 = f 69 ∧ f 69 = f 80) :=
    hf 58 (by decide) 69 (by decide) (by decide) (by decide)
  have e183 : ¬ (f 62 = f 69 ∧ f 69 = f 76) :=
    hf 62 (by decide) 69 (by decide) (by decide) (by decide)
  have e188 : ¬ (f 69 = f 77 ∧ f 77 = f 85) :=
    hf 69 (by decide) 77 (by decide) (by decide) (by decide)
  have e217 : ¬ (f 105 = f 119 ∧ f 119 = f 133) :=
    hf 105 (by decide) 119 (by decide) (by decide) (by decide)
  have e247 : ¬ (f 130 = f 133 ∧ f 133 = f 136) :=
    hf 130 (by decide) 133 (by decide) (by decide) (by decide)
  have e248 : ¬ (f 133 = f 135 ∧ f 135 = f 137) :=
    hf 133 (by decide) 135 (by decide) (by decide) (by decide)
  have e249 : ¬ (f 135 = f 136 ∧ f 136 = f 137) :=
    hf 135 (by decide) 136 (by decide) (by decide) (by decide)
  rcases colors2 (f 19) with h1 | h2
  ·
    have h3 : f 44 = 1 := (colors2 _).resolve_left (forbid1 e111 h1 h0)
    have h4 : f 119 = 1 := (colors2 _).resolve_left (forbid2 e114 h1 h0)
    rcases colors2 (f 76) with h5 | h6
    ·
      have h7 : f 133 = 1 := (colors2 _).resolve_left (forbid2 e115 h1 h5)
      have h8 : f 62 = 1 := (colors2 _).resolve_left (forbid0 e183 h0 h5)
      have h9 : f 105 = 0 := (colors2 _).resolve_right (forbid0 e217 h4 h7)
      have h10 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e47 h8 h4)
      have h11 : f 80 = 0 := (colors2 _).resolve_right (forbid2 e172 h3 h8)
      have h12 : f 33 = 1 := (colors2 _).resolve_left (forbid0 e148 h0 h9)
      have h14 : f 37 = 1 := (colors2 _).resolve_left (forbid1 e45 h10 h0)
      have h15 : f 58 = 1 := (colors2 _).resolve_left (forbid0 e176 h0 h11)
      have h16 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e64 h12 h15)
      have h20 : f 30 = 0 := (colors2 _).resolve_right (forbid0 e132 h14 h3)
      exact e63 ⟨h16.trans h1.symm, h1.trans h20.symm⟩
    ·
      have h25 : f 33 = 0 := (colors2 _).resolve_right (forbid0 e149 h6 h4)
      have h26 : f 60 = 0 := (colors2 _).resolve_right (forbid1 e171 h3 h6)
      have h27 : f 108 = 0 := (colors2 _).resolve_right (forbid2 e173 h3 h6)
      have h28 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e43 h1 h25)
      have h31 : f 30 = 1 := (colors2 _).resolve_left (forbid0 e135 h0 h27)
      have h32 : f 62 = 0 := (colors2 _).resolve_right (forbid1 e47 h28 h4)
      have h37 : f 58 = 0 := (colors2 _).resolve_right (forbid2 e133 h31 h3)
      exact e174 ⟨h37.trans h26.symm, h26.trans h32.symm⟩
  ·
    rcases colors2 (f 1) with h42 | h43
    ·
      have h44 : f 137 = 1 := (colors2 _).resolve_left (forbid2 e16 h42 h0)
      rcases colors2 (f 135) with h45 | h46
      ·
        have h47 : f 68 = 1 := (colors2 _).resolve_left (forbid1 e15 h42 h45)
        have h48 : f 3 = 1 := (colors2 _).resolve_left (forbid0 e39 h0 h45)
        have h49 : f 133 = 0 := (colors2 _).resolve_right (forbid2 e38 h48 h47)
        have h51 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e48 h0 h49)
        have h52 : f 33 = 0 := (colors2 _).resolve_right (forbid2 e43 h51 h2)
        have h53 : f 17 = 1 := (colors2 _).resolve_left (forbid1 e7 h42 h52)
        have h57 : f 29 = 0 := (colors2 _).resolve_right (forbid2 e42 h51 h53)
        have h58 : f 15 = 0 := (colors2 _).resolve_right (forbid0 e85 h53 h2)
        exact e6 ⟨h42.trans h58.symm, h58.trans h57.symm⟩
      ·
        have h71 : f 77 = 0 := (colors2 _).resolve_right (forbid1 e116 h2 h46)
        have h72 : f 133 = 0 := (colors2 _).resolve_right (forbid0 e248 h46 h44)
        have h73 : f 136 = 0 := (colors2 _).resolve_right (forbid1 e249 h46 h44)
        have h74 : f 18 = 1 := (colors2 _).resolve_left (forbid0 e110 h71 h73)
        have h75 : f 85 = 1 := (colors2 _).resolve_left (forbid2 e188 h0 h71)
        have h77 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e48 h0 h72)
        have h78 : f 130 = 1 := (colors2 _).resolve_left (forbid0 e247 h72 h73)
        have h79 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e26 h0 h73)
        have h80 : f 10 = 0 := (colors2 _).resolve_right (forbid1 e19 h79 h74)
        have h84 : f 40 = 0 := (colors2 _).resolve_right (forbid0 e170 h75 h78)
        have h91 : f 70 = 0 := (colors2 _).resolve_right (forbid1 e49 h77 h46)
        exact e81 ⟨h80.trans h84.symm, h84.trans h91.symm⟩
    ·
      have h97 : f 10 = 0 := (colors2 _).resolve_right (forbid1 e5 h43 h2)
      have h98 : f 37 = 0 := (colors2 _).resolve_right (forbid2 e8 h43 h2)
      have h99 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e45 h98 h0)
      have h100 : f 3 = 0 := (colors2 _).resolve_right (forbid1 e1 h43 h99)
      have h101 : f 9 = 0 := (colors2 _).resolve_right (forbid2 e2 h43 h99)
      have h104 : f 15 = 1 := (colors2 _).resolve_left (forbid2 e28 h100 h101)
      have h109 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e62 h101 h97)
      exact e3 ⟨h43.trans h109.symm, h109.trans h104.symm⟩

theorem chromatic137 : Exact support137 3 :=
  exact_succ (k := 2) upper137 lower137
theorem first_class_size137 : (support137.filter (fun x => coloring137 x = 0)).card = 26 := by decide

#print axioms chromatic137
#print axioms first_class_size137

def support138 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 16, 20, 21, 22, 24, 25, 27, 31, 33, 34, 36, 37, 55, 56, 58, 62, 63, 64, 66, 67, 69, 73, 74, 75, 77, 78, 80, 84, 86, 103, 104, 106, 107, 108, 111, 112, 114, 118, 119, 121, 122, 123, 129, 131, 132, 133, 136, 137, 138] : List ℕ).toFinset

def coloring138 (x : ℕ) : Fin 3 :=
  if (0x3180680000000512808c58000000a310342 : ℕ).testBit x then 0 else
  if (0x2200019800000044010000000681000428 : ℕ).testBit x then 1 else 2

theorem upper138 : Colorable support138 3 :=
  Or.inr ⟨coloring138, by decide⟩

theorem lower138 : ¬ Colorable support138 2 := by
  apply noTwo_of_fixed 64 (by decide)
  intro f hf h0
  have e12 : ¬ (f 2 = f 6 ∧ f 6 = f 10) :=
    hf 2 (by decide) 6 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 2 = f 62 ∧ f 62 = f 122) :=
    hf 2 (by decide) 62 (by decide) (by decide) (by decide)
  have e42 : ¬ (f 6 = f 8 ∧ f 8 = f 10) :=
    hf 6 (by decide) 8 (by decide) (by decide) (by decide)
  have e47 : ¬ (f 6 = f 36 ∧ f 36 = f 66) :=
    hf 6 (by decide) 36 (by decide) (by decide) (by decide)
  have e50 : ¬ (f 6 = f 62 ∧ f 62 = f 118) :=
    hf 6 (by decide) 62 (by decide) (by decide) (by decide)
  have e51 : ¬ (f 6 = f 64 ∧ f 64 = f 122) :=
    hf 6 (by decide) 64 (by decide) (by decide) (by decide)
  have e58 : ¬ (f 8 = f 36 ∧ f 36 = f 64) :=
    hf 8 (by decide) 36 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 8 = f 63 ∧ f 63 = f 118) :=
    hf 8 (by decide) 63 (by decide) (by decide) (by decide)
  have e77 : ¬ (f 10 = f 36 ∧ f 36 = f 62) :=
    hf 10 (by decide) 36 (by decide) (by decide) (by decide)
  have e81 : ¬ (f 10 = f 64 ∧ f 64 = f 118) :=
    hf 10 (by decide) 64 (by decide) (by decide) (by decide)
  have e82 : ¬ (f 10 = f 66 ∧ f 66 = f 122) :=
    hf 10 (by decide) 66 (by decide) (by decide) (by decide)
  have e154 : ¬ (f 36 = f 55 ∧ f 55 = f 74) :=
    hf 36 (by decide) 55 (by decide) (by decide) (by decide)
  have e158 : ¬ (f 36 = f 77 ∧ f 77 = f 118) :=
    hf 36 (by decide) 77 (by decide) (by decide) (by decide)
  have e167 : ¬ (f 55 = f 62 ∧ f 62 = f 69) :=
    hf 55 (by decide) 62 (by decide) (by decide) (by decide)
  have e169 : ¬ (f 55 = f 66 ∧ f 66 = f 77) :=
    hf 55 (by decide) 66 (by decide) (by decide) (by decide)
  have e177 : ¬ (f 62 = f 63 ∧ f 63 = f 64) :=
    hf 62 (by decide) 63 (by decide) (by decide) (by decide)
  have e178 : ¬ (f 62 = f 64 ∧ f 64 = f 66) :=
    hf 62 (by decide) 64 (by decide) (by decide) (by decide)
  have e182 : ¬ (f 63 = f 66 ∧ f 66 = f 69) :=
    hf 63 (by decide) 66 (by decide) (by decide) (by decide)
  have e184 : ¬ (f 64 = f 69 ∧ f 69 = f 74) :=
    hf 64 (by decide) 69 (by decide) (by decide) (by decide)
  rcases colors2 (f 62) with h1 | h2
  ·
    have h3 : f 63 = 1 := (colors2 _).resolve_left (forbid1 e177 h1 h0)
    have h4 : f 66 = 1 := (colors2 _).resolve_left (forbid2 e178 h1 h0)
    have h5 : f 69 = 0 := (colors2 _).resolve_right (forbid2 e182 h3 h4)
    have h6 : f 55 = 1 := (colors2 _).resolve_left (forbid0 e167 h1 h5)
    have h7 : f 74 = 1 := (colors2 _).resolve_left (forbid2 e184 h0 h5)
    have h8 : f 36 = 0 := (colors2 _).resolve_right (forbid0 e154 h6 h7)
    have h9 : f 77 = 0 := (colors2 _).resolve_right (forbid2 e169 h6 h4)
    have h12 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e58 h8 h0)
    have h15 : f 118 = 1 := (colors2 _).resolve_left (forbid2 e158 h8 h9)
    exact e62 ⟨h12.trans h3.symm, h3.trans h15.symm⟩
  ·
    rcases colors2 (f 10) with h24 | h25
    ·
      have h27 : f 118 = 1 := (colors2 _).resolve_left (forbid2 e81 h24 h0)
      have h28 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e50 h2 h27)
      have h29 : f 2 = 1 := (colors2 _).resolve_left (forbid0 e12 h28 h24)
      have h31 : f 122 = 1 := (colors2 _).resolve_left (forbid2 e51 h28 h0)
      exact e18 ⟨h29.trans h2.symm, h2.trans h31.symm⟩
    ·
      have h33 : f 36 = 0 := (colors2 _).resolve_right (forbid1 e77 h25 h2)
      have h35 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e58 h33 h0)
      have h37 : f 6 = 0 := (colors2 _).resolve_right (forbid0 e42 h35 h25)
      have h41 : f 66 = 1 := (colors2 _).resolve_left (forbid2 e47 h37 h33)
      have h42 : f 122 = 1 := (colors2 _).resolve_left (forbid2 e51 h37 h0)
      exact e82 ⟨h25.trans h41.symm, h41.trans h42.symm⟩

theorem chromatic138 : Exact support138 3 :=
  exact_succ (k := 2) upper138 lower138
theorem first_class_size138 : (support138.filter (fun x => coloring138 x = 0)).card = 27 := by decide

#print axioms chromatic138
#print axioms first_class_size138

def support139 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 16, 17, 18, 20, 21, 27, 28, 29, 33, 34, 35, 37, 43, 44, 55, 57, 59, 60, 62, 63, 64, 68, 69, 70, 78, 79, 80, 88, 100, 102, 106, 107, 109, 110, 111, 115, 118, 121, 122, 123, 125, 128, 129, 130, 134, 135, 137, 138, 139] : List ℕ).toFinset

def coloring139 (x : ℕ) : Fin 3 :=
  if (0x6032808c410010040001880182c00230046 : ℕ).testBit x then 0 else
  if (0x8c002400000000180614200000228040100 : ℕ).testBit x then 1 else 2

theorem upper139 : Colorable support139 3 :=
  Or.inr ⟨coloring139, by decide⟩

theorem lower139 : ¬ Colorable support139 2 := by
  apply noTwo_of_fixed 69 (by decide)
  intro f hf h0
  have e1 : ¬ (f 1 = f 3 ∧ f 3 = f 5) :=
    hf 1 (by decide) 3 (by decide) (by decide) (by decide)
  have e3 : ¬ (f 1 = f 9 ∧ f 9 = f 17) :=
    hf 1 (by decide) 9 (by decide) (by decide) (by decide)
  have e4 : ¬ (f 1 = f 17 ∧ f 17 = f 33) :=
    hf 1 (by decide) 17 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 1 = f 29 ∧ f 29 = f 57) :=
    hf 1 (by decide) 29 (by decide) (by decide) (by decide)
  have e13 : ¬ (f 1 = f 69 ∧ f 69 = f 137) :=
    hf 1 (by decide) 69 (by decide) (by decide) (by decide)
  have e14 : ¬ (f 1 = f 70 ∧ f 70 = f 139) :=
    hf 1 (by decide) 70 (by decide) (by decide) (by decide)
  have e17 : ¬ (f 2 = f 9 ∧ f 9 = f 16) :=
    hf 2 (by decide) 9 (by decide) (by decide) (by decide)
  have e18 : ¬ (f 2 = f 10 ∧ f 10 = f 18) :=
    hf 2 (by decide) 10 (by decide) (by decide) (by decide)
  have e21 : ¬ (f 2 = f 35 ∧ f 35 = f 68) :=
    hf 2 (by decide) 35 (by decide) (by decide) (by decide)
  have e25 : ¬ (f 2 = f 70 ∧ f 70 = f 138) :=
    hf 2 (by decide) 70 (by decide) (by decide) (by decide)
  have e39 : ¬ (f 3 = f 69 ∧ f 69 = f 135) :=
    hf 3 (by decide) 69 (by decide) (by decide) (by decide)
  have e40 : ¬ (f 3 = f 70 ∧ f 70 = f 137) :=
    hf 3 (by decide) 70 (by decide) (by decide) (by decide)
  have e41 : ¬ (f 5 = f 16 ∧ f 16 = f 27) :=
    hf 5 (by decide) 16 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 5 = f 20 ∧ f 20 = f 35) :=
    hf 5 (by decide) 20 (by decide) (by decide) (by decide)
  have e51 : ¬ (f 5 = f 70 ∧ f 70 = f 135) :=
    hf 5 (by decide) 70 (by decide) (by decide) (by decide)
  have e64 : ¬ (f 8 = f 9 ∧ f 9 = f 10) :=
    hf 8 (by decide) 9 (by decide) (by decide) (by decide)
  have e68 : ¬ (f 8 = f 35 ∧ f 35 = f 62) :=
    hf 8 (by decide) 35 (by decide) (by decide) (by decide)
  have e69 : ¬ (f 8 = f 43 ∧ f 43 = f 78) :=
    hf 8 (by decide) 43 (by decide) (by decide) (by decide)
  have e76 : ¬ (f 8 = f 69 ∧ f 69 = f 130) :=
    hf 8 (by decide) 69 (by decide) (by decide) (by decide)
  have e77 : ¬ (f 9 = f 18 ∧ f 18 = f 27) :=
    hf 9 (by decide) 18 (by decide) (by decide) (by decide)
  have e79 : ¬ (f 9 = f 33 ∧ f 33 = f 57) :=
    hf 9 (by decide) 33 (by decide) (by decide) (by decide)
  have e86 : ¬ (f 10 = f 27 ∧ f 27 = f 44) :=
    hf 10 (by decide) 27 (by decide) (by decide) (by decide)
  have e95 : ¬ (f 16 = f 17 ∧ f 17 = f 18) :=
    hf 16 (by decide) 17 (by decide) (by decide) (by decide)
  have e96 : ¬ (f 16 = f 18 ∧ f 18 = f 20) :=
    hf 16 (by decide) 18 (by decide) (by decide) (by decide)
  have e97 : ¬ (f 16 = f 43 ∧ f 43 = f 70) :=
    hf 16 (by decide) 43 (by decide) (by decide) (by decide)
  have e102 : ¬ (f 17 = f 37 ∧ f 37 = f 57) :=
    hf 17 (by decide) 37 (by decide) (by decide) (by decide)
  have e103 : ¬ (f 17 = f 43 ∧ f 43 = f 69) :=
    hf 17 (by decide) 43 (by decide) (by decide) (by decide)
  have e107 : ¬ (f 17 = f 69 ∧ f 69 = f 121) :=
    hf 17 (by decide) 69 (by decide) (by decide) (by decide)
  have e109 : ¬ (f 17 = f 78 ∧ f 78 = f 139) :=
    hf 17 (by decide) 78 (by decide) (by decide) (by decide)
  have e110 : ¬ (f 18 = f 43 ∧ f 43 = f 68) :=
    hf 18 (by decide) 43 (by decide) (by decide) (by decide)
  have e111 : ¬ (f 18 = f 44 ∧ f 44 = f 70) :=
    hf 18 (by decide) 44 (by decide) (by decide) (by decide)
  have e117 : ¬ (f 18 = f 70 ∧ f 70 = f 122) :=
    hf 18 (by decide) 70 (by decide) (by decide) (by decide)
  have e120 : ¬ (f 20 = f 44 ∧ f 44 = f 68) :=
    hf 20 (by decide) 44 (by decide) (by decide) (by decide)
  have e144 : ¬ (f 29 = f 33 ∧ f 33 = f 37) :=
    hf 29 (by decide) 33 (by decide) (by decide) (by decide)
  have e162 : ¬ (f 35 = f 78 ∧ f 78 = f 121) :=
    hf 35 (by decide) 78 (by decide) (by decide) (by decide)
  have e186 : ¬ (f 62 = f 70 ∧ f 70 = f 78) :=
    hf 62 (by decide) 70 (by decide) (by decide) (by decide)
  have e189 : ¬ (f 68 = f 69 ∧ f 69 = f 70) :=
    hf 68 (by decide) 69 (by decide) (by decide) (by decide)
  have e245 : ¬ (f 122 = f 130 ∧ f 130 = f 138) :=
    hf 122 (by decide) 130 (by decide) (by decide) (by decide)
  rcases colors2 (f 70) with h1 | h2
  ·
    have h3 : f 68 = 1 := (colors2 _).resolve_left (forbid0 e189 h0 h1)
    rcases colors2 (f 18) with h4 | h5
    ·
      have h6 : f 44 = 1 := (colors2 _).resolve_left (forbid1 e111 h4 h1)
      have h7 : f 122 = 1 := (colors2 _).resolve_left (forbid2 e117 h4 h1)
      have h8 : f 20 = 0 := (colors2 _).resolve_right (forbid0 e120 h6 h3)
      have h9 : f 16 = 1 := (colors2 _).resolve_left (forbid0 e96 h4 h8)
      rcases colors2 (f 2) with h11 | h12
      ·
        have h13 : f 10 = 1 := (colors2 _).resolve_left (forbid1 e18 h11 h4)
        have h15 : f 138 = 1 := (colors2 _).resolve_left (forbid2 e25 h11 h1)
        have h16 : f 27 = 0 := (colors2 _).resolve_right (forbid1 e86 h13 h6)
        have h22 : f 130 = 0 := (colors2 _).resolve_right (forbid1 e245 h7 h15)
        have h23 : f 9 = 1 := (colors2 _).resolve_left (forbid0 e77 h4 h16)
        have h37 : f 8 = 1 := (colors2 _).resolve_left (forbid0 e76 h0 h22)
        exact e64 ⟨h37.trans h23.symm, h23.trans h13.symm⟩
      ·
        have h39 : f 9 = 0 := (colors2 _).resolve_right (forbid1 e17 h12 h9)
        have h40 : f 35 = 0 := (colors2 _).resolve_right (forbid1 e21 h12 h3)
        have h44 : f 27 = 1 := (colors2 _).resolve_left (forbid2 e77 h39 h4)
        have h49 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e43 h8 h40)
        exact e41 ⟨h49.trans h9.symm, h9.trans h44.symm⟩
    ·
      have h60 : f 43 = 0 := (colors2 _).resolve_right (forbid1 e110 h5 h3)
      have h62 : f 16 = 1 := (colors2 _).resolve_left (forbid0 e97 h60 h1)
      have h63 : f 17 = 1 := (colors2 _).resolve_left (forbid0 e103 h60 h0)
      exact e95 ⟨h62.trans h63.symm, h63.trans h5.symm⟩
  ·
    rcases colors2 (f 1) with h65 | h66
    ·
      have h68 : f 137 = 1 := (colors2 _).resolve_left (forbid2 e13 h65 h0)
      have h69 : f 3 = 0 := (colors2 _).resolve_right (forbid0 e40 h2 h68)
      have h71 : f 5 = 1 := (colors2 _).resolve_left (forbid2 e1 h65 h69)
      have h72 : f 135 = 1 := (colors2 _).resolve_left (forbid2 e39 h69 h0)
      exact e51 ⟨h71.trans h2.symm, h2.trans h72.symm⟩
    ·
      have h77 : f 139 = 0 := (colors2 _).resolve_right (forbid2 e14 h66 h2)
      rcases colors2 (f 17) with h78 | h79
      ·
        have h80 : f 43 = 1 := (colors2 _).resolve_left (forbid1 e103 h78 h0)
        have h81 : f 121 = 1 := (colors2 _).resolve_left (forbid2 e107 h78 h0)
        have h82 : f 78 = 1 := (colors2 _).resolve_left (forbid1 e109 h78 h77)
        have h83 : f 8 = 0 := (colors2 _).resolve_right (forbid0 e69 h80 h82)
        have h85 : f 35 = 0 := (colors2 _).resolve_right (forbid0 e162 h82 h81)
        have h86 : f 62 = 0 := (colors2 _).resolve_right (forbid0 e186 h2 h82)
        exact e68 ⟨h83.trans h85.symm, h85.trans h86.symm⟩
      ·
        have h87 : f 9 = 0 := (colors2 _).resolve_right (forbid1 e3 h66 h79)
        have h88 : f 33 = 0 := (colors2 _).resolve_right (forbid2 e4 h66 h79)
        have h91 : f 57 = 1 := (colors2 _).resolve_left (forbid2 e79 h87 h88)
        have h97 : f 29 = 0 := (colors2 _).resolve_right (forbid1 e7 h66 h91)
        have h98 : f 37 = 0 := (colors2 _).resolve_right (forbid1 e102 h79 h91)
        exact e144 ⟨h97.trans h88.symm, h88.trans h98.symm⟩

theorem chromatic139 : Exact support139 3 :=
  exact_succ (k := 2) upper139 lower139
theorem first_class_size139 : (support139.filter (fun x => coloring139 x = 0)).card = 27 := by decide

#print axioms chromatic139
#print axioms first_class_size139

def support140 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 15, 16, 18, 24, 27, 29, 30, 31, 34, 35, 37, 41, 51, 55, 56, 57, 59, 60, 62, 66, 67, 68, 70, 71, 73, 77, 78, 79, 82, 92, 106, 110, 111, 112, 114, 115, 119, 121, 122, 124, 125, 126, 131, 132, 134, 135, 138, 139, 140] : List ℕ).toFinset

def coloring140 (x : ℕ) : Fin 3 :=
  if (0x8c032814400000400844308002c09018602 : ℕ).testBit x then 0 else
  if (0x1008400c800000002250108002004004010c : ℕ).testBit x then 1 else 2

theorem upper140 : Colorable support140 3 :=
  Or.inr ⟨coloring140, by decide⟩

theorem lower140 : ¬ Colorable support140 2 := by
  apply noTwo_of_fixed 73 (by decide)
  intro f hf h0
  have e5 : ¬ (f 1 = f 16 ∧ f 16 = f 31) :=
    hf 1 (by decide) 16 (by decide) (by decide) (by decide)
  have e7 : ¬ (f 1 = f 29 ∧ f 29 = f 57) :=
    hf 1 (by decide) 29 (by decide) (by decide) (by decide)
  have e34 : ¬ (f 3 = f 9 ∧ f 9 = f 15) :=
    hf 3 (by decide) 9 (by decide) (by decide) (by decide)
  have e36 : ¬ (f 3 = f 16 ∧ f 16 = f 29) :=
    hf 3 (by decide) 16 (by decide) (by decide) (by decide)
  have e41 : ¬ (f 3 = f 35 ∧ f 35 = f 67) :=
    hf 3 (by decide) 35 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 3 = f 41 ∧ f 41 = f 79) :=
    hf 3 (by decide) 41 (by decide) (by decide) (by decide)
  have e47 : ¬ (f 3 = f 67 ∧ f 67 = f 131) :=
    hf 3 (by decide) 67 (by decide) (by decide) (by decide)
  have e87 : ¬ (f 9 = f 41 ∧ f 41 = f 73) :=
    hf 9 (by decide) 41 (by decide) (by decide) (by decide)
  have e100 : ¬ (f 15 = f 35 ∧ f 35 = f 55) :=
    hf 15 (by decide) 35 (by decide) (by decide) (by decide)
  have e102 : ¬ (f 15 = f 41 ∧ f 41 = f 67) :=
    hf 15 (by decide) 41 (by decide) (by decide) (by decide)
  have e131 : ¬ (f 27 = f 29 ∧ f 29 = f 31) :=
    hf 27 (by decide) 29 (by decide) (by decide) (by decide)
  have e137 : ¬ (f 27 = f 79 ∧ f 79 = f 131) :=
    hf 27 (by decide) 79 (by decide) (by decide) (by decide)
  have e139 : ¬ (f 29 = f 35 ∧ f 35 = f 41) :=
    hf 29 (by decide) 35 (by decide) (by decide) (by decide)
  have e140 : ¬ (f 29 = f 51 ∧ f 51 = f 73) :=
    hf 29 (by decide) 51 (by decide) (by decide) (by decide)
  have e166 : ¬ (f 35 = f 57 ∧ f 57 = f 79) :=
    hf 35 (by decide) 57 (by decide) (by decide) (by decide)
  have e175 : ¬ (f 41 = f 57 ∧ f 57 = f 73) :=
    hf 41 (by decide) 57 (by decide) (by decide) (by decide)
  have e180 : ¬ (f 51 = f 59 ∧ f 59 = f 67) :=
    hf 51 (by decide) 59 (by decide) (by decide) (by decide)
  have e181 : ¬ (f 51 = f 62 ∧ f 62 = f 73) :=
    hf 51 (by decide) 62 (by decide) (by decide) (by decide)
  have e182 : ¬ (f 55 = f 56 ∧ f 56 = f 57) :=
    hf 55 (by decide) 56 (by decide) (by decide) (by decide)
  have e184 : ¬ (f 55 = f 66 ∧ f 66 = f 77) :=
    hf 55 (by decide) 66 (by decide) (by decide) (by decide)
  have e185 : ¬ (f 55 = f 67 ∧ f 67 = f 79) :=
    hf 55 (by decide) 67 (by decide) (by decide) (by decide)
  have e188 : ¬ (f 56 = f 67 ∧ f 67 = f 78) :=
    hf 56 (by decide) 67 (by decide) (by decide) (by decide)
  have e189 : ¬ (f 57 = f 62 ∧ f 62 = f 67) :=
    hf 57 (by decide) 62 (by decide) (by decide) (by decide)
  have e190 : ¬ (f 57 = f 67 ∧ f 67 = f 77) :=
    hf 57 (by decide) 67 (by decide) (by decide) (by decide)
  have e192 : ¬ (f 59 = f 66 ∧ f 66 = f 73) :=
    hf 59 (by decide) 66 (by decide) (by decide) (by decide)
  have e193 : ¬ (f 59 = f 68 ∧ f 68 = f 77) :=
    hf 59 (by decide) 68 (by decide) (by decide) (by decide)
  have e201 : ¬ (f 66 = f 67 ∧ f 67 = f 68) :=
    hf 66 (by decide) 67 (by decide) (by decide) (by decide)
  have e205 : ¬ (f 67 = f 73 ∧ f 73 = f 79) :=
    hf 67 (by decide) 73 (by decide) (by decide) (by decide)
  have e206 : ¬ (f 68 = f 73 ∧ f 73 = f 78) :=
    hf 68 (by decide) 73 (by decide) (by decide) (by decide)
  rcases colors2 (f 67) with h1 | h2
  ·
    have h4 : f 79 = 1 := (colors2 _).resolve_left (forbid2 e205 h1 h0)
    rcases colors2 (f 41) with h5 | h6
    ·
      have h7 : f 9 = 1 := (colors2 _).resolve_left (forbid0 e87 h5 h0)
      have h8 : f 15 = 1 := (colors2 _).resolve_left (forbid0 e102 h5 h1)
      have h9 : f 57 = 1 := (colors2 _).resolve_left (forbid1 e175 h5 h0)
      have h10 : f 3 = 0 := (colors2 _).resolve_right (forbid0 e34 h7 h8)
      have h13 : f 35 = 0 := (colors2 _).resolve_right (forbid0 e166 h9 h4)
      exact e41 ⟨h10.trans h13.symm, h13.trans h1.symm⟩
    ·
      have h15 : f 3 = 0 := (colors2 _).resolve_right (forbid0 e43 h6 h4)
      have h17 : f 35 = 1 := (colors2 _).resolve_left (forbid1 e41 h15 h1)
      have h18 : f 131 = 1 := (colors2 _).resolve_left (forbid2 e47 h15 h1)
      have h19 : f 29 = 0 := (colors2 _).resolve_right (forbid0 e139 h17 h6)
      have h20 : f 57 = 0 := (colors2 _).resolve_right (forbid1 e166 h17 h4)
      have h22 : f 27 = 0 := (colors2 _).resolve_right (forbid0 e137 h4 h18)
      have h23 : f 1 = 1 := (colors2 _).resolve_left (forbid0 e7 h19 h20)
      have h24 : f 16 = 1 := (colors2 _).resolve_left (forbid1 e36 h15 h19)
      have h26 : f 31 = 1 := (colors2 _).resolve_left (forbid2 e131 h22 h19)
      exact e5 ⟨h23.trans h24.symm, h24.trans h26.symm⟩
  ·
    rcases colors2 (f 51) with h38 | h39
    ·
      have h40 : f 29 = 1 := (colors2 _).resolve_left (forbid0 e140 h38 h0)
      have h41 : f 62 = 1 := (colors2 _).resolve_left (forbid1 e181 h38 h0)
      have h42 : f 57 = 0 := (colors2 _).resolve_right (forbid0 e189 h41 h2)
      have h43 : f 41 = 1 := (colors2 _).resolve_left (forbid0 e175 h42 h0)
      have h44 : f 15 = 0 := (colors2 _).resolve_right (forbid0 e102 h43 h2)
      have h45 : f 35 = 0 := (colors2 _).resolve_right (forbid1 e139 h40 h43)
      have h46 : f 55 = 1 := (colors2 _).resolve_left (forbid2 e100 h44 h45)
      have h48 : f 79 = 1 := (colors2 _).resolve_left (forbid2 e166 h45 h42)
      exact e185 ⟨h46.trans h2.symm, h2.trans h48.symm⟩
    ·
      have h54 : f 59 = 0 := (colors2 _).resolve_right (forbid1 e180 h39 h2)
      have h56 : f 66 = 1 := (colors2 _).resolve_left (forbid1 e192 h54 h0)
      have h57 : f 68 = 0 := (colors2 _).resolve_right (forbid2 e201 h56 h2)
      have h59 : f 77 = 1 := (colors2 _).resolve_left (forbid2 e193 h54 h57)
      have h60 : f 78 = 1 := (colors2 _).resolve_left (forbid2 e206 h57 h0)
      have h63 : f 55 = 0 := (colors2 _).resolve_right (forbid0 e184 h56 h59)
      have h64 : f 57 = 0 := (colors2 _).resolve_right (forbid0 e190 h2 h59)
      have h67 : f 56 = 0 := (colors2 _).resolve_right (forbid0 e188 h2 h60)
      exact e182 ⟨h63.trans h67.symm, h67.trans h64.symm⟩

theorem chromatic140 : Exact support140 3 :=
  exact_succ (k := 2) upper140 lower140
theorem first_class_size140 : (support140.filter (fun x => coloring140 x = 0)).card = 27 := by decide

#print axioms chromatic140
#print axioms first_class_size140

def support141 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 12, 13, 14, 16, 17, 19, 21, 24, 27, 28, 31, 33, 36, 37, 42, 43, 44, 59, 61, 63, 66, 68, 69, 74, 76, 77, 79, 80, 81, 88, 92, 98, 100, 106, 109, 111, 114, 115, 118, 121, 123, 125, 126, 128, 129, 130, 134, 136, 137, 139, 140, 141] : List ℕ).toFinset

def coloring141 (x : ℕ) : Fin 3 :=
  if (0x143600884141001a000800010300003306c : ℕ).testBit x then 0 else
  if (0x18000a002000010210242000040008284000 : ℕ).testBit x then 1 else 2

theorem upper141 : Colorable support141 3 :=
  Or.inr ⟨coloring141, by decide⟩

theorem lower141 : ¬ Colorable support141 2 := by
  apply noTwo_of_fixed 79 (by decide)
  intro f hf h0
  have e27 : ¬ (f 5 = f 12 ∧ f 12 = f 19) :=
    hf 5 (by decide) 12 (by decide) (by decide) (by decide)
  have e34 : ¬ (f 5 = f 37 ∧ f 37 = f 69) :=
    hf 5 (by decide) 37 (by decide) (by decide) (by decide)
  have e35 : ¬ (f 5 = f 42 ∧ f 42 = f 79) :=
    hf 5 (by decide) 42 (by decide) (by decide) (by decide)
  have e36 : ¬ (f 5 = f 43 ∧ f 43 = f 81) :=
    hf 5 (by decide) 43 (by decide) (by decide) (by decide)
  have e37 : ¬ (f 5 = f 63 ∧ f 63 = f 121) :=
    hf 5 (by decide) 63 (by decide) (by decide) (by decide)
  have e60 : ¬ (f 12 = f 28 ∧ f 28 = f 44) :=
    hf 12 (by decide) 28 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 12 = f 43 ∧ f 43 = f 74) :=
    hf 12 (by decide) 43 (by decide) (by decide) (by decide)
  have e62 : ¬ (f 12 = f 44 ∧ f 44 = f 76) :=
    hf 12 (by decide) 44 (by decide) (by decide) (by decide)
  have e65 : ¬ (f 12 = f 69 ∧ f 69 = f 126) :=
    hf 12 (by decide) 69 (by decide) (by decide) (by decide)
  have e73 : ¬ (f 13 = f 61 ∧ f 61 = f 109) :=
    hf 13 (by decide) 61 (by decide) (by decide) (by decide)
  have e77 : ¬ (f 13 = f 77 ∧ f 77 = f 141) :=
    hf 13 (by decide) 77 (by decide) (by decide) (by decide)
  have e94 : ¬ (f 17 = f 69 ∧ f 69 = f 121) :=
    hf 17 (by decide) 69 (by decide) (by decide) (by decide)
  have e95 : ¬ (f 17 = f 77 ∧ f 77 = f 137) :=
    hf 17 (by decide) 77 (by decide) (by decide) (by decide)
  have e96 : ¬ (f 17 = f 79 ∧ f 79 = f 141) :=
    hf 17 (by decide) 79 (by decide) (by decide) (by decide)
  have e97 : ¬ (f 19 = f 28 ∧ f 28 = f 37) :=
    hf 19 (by decide) 28 (by decide) (by decide) (by decide)
  have e99 : ¬ (f 19 = f 44 ∧ f 44 = f 69) :=
    hf 19 (by decide) 44 (by decide) (by decide) (by decide)
  have e105 : ¬ (f 21 = f 42 ∧ f 42 = f 63) :=
    hf 21 (by decide) 42 (by decide) (by decide) (by decide)
  have e108 : ¬ (f 21 = f 79 ∧ f 79 = f 137) :=
    hf 21 (by decide) 79 (by decide) (by decide) (by decide)
  have e126 : ¬ (f 28 = f 77 ∧ f 77 = f 126) :=
    hf 28 (by decide) 77 (by decide) (by decide) (by decide)
  have e141 : ¬ (f 37 = f 59 ∧ f 59 = f 81) :=
    hf 37 (by decide) 59 (by decide) (by decide) (by decide)
  have e144 : ¬ (f 37 = f 79 ∧ f 79 = f 121) :=
    hf 37 (by decide) 79 (by decide) (by decide) (by decide)
  have e148 : ¬ (f 42 = f 43 ∧ f 43 = f 44) :=
    hf 42 (by decide) 43 (by decide) (by decide) (by decide)
  have e149 : ¬ (f 42 = f 59 ∧ f 59 = f 76) :=
    hf 42 (by decide) 59 (by decide) (by decide) (by decide)
  have e159 : ¬ (f 44 = f 59 ∧ f 59 = f 74) :=
    hf 44 (by decide) 59 (by decide) (by decide) (by decide)
  have e167 : ¬ (f 59 = f 69 ∧ f 69 = f 79) :=
    hf 59 (by decide) 69 (by decide) (by decide) (by decide)
  have e171 : ¬ (f 61 = f 69 ∧ f 69 = f 77) :=
    hf 61 (by decide) 69 (by decide) (by decide) (by decide)
  have e177 : ¬ (f 63 = f 100 ∧ f 100 = f 137) :=
    hf 63 (by decide) 100 (by decide) (by decide) (by decide)
  have e186 : ¬ (f 69 = f 74 ∧ f 74 = f 79) :=
    hf 69 (by decide) 74 (by decide) (by decide) (by decide)
  have e193 : ¬ (f 77 = f 79 ∧ f 79 = f 81) :=
    hf 77 (by decide) 79 (by decide) (by decide) (by decide)
  have e195 : ¬ (f 77 = f 109 ∧ f 109 = f 141) :=
    hf 77 (by decide) 109 (by decide) (by decide) (by decide)
  have e197 : ¬ (f 79 = f 100 ∧ f 100 = f 121) :=
    hf 79 (by decide) 100 (by decide) (by decide) (by decide)
  have e198 : ¬ (f 79 = f 109 ∧ f 109 = f 139) :=
    hf 79 (by decide) 109 (by decide) (by decide) (by decide)
  have e200 : ¬ (f 81 = f 109 ∧ f 109 = f 137) :=
    hf 81 (by decide) 109 (by decide) (by decide) (by decide)
  have e243 : ¬ (f 137 = f 139 ∧ f 139 = f 141) :=
    hf 137 (by decide) 139 (by decide) (by decide) (by decide)
  rcases colors2 (f 69) with h1 | h2
  ·
    have h3 : f 59 = 1 := (colors2 _).resolve_left (forbid0 e167 h1 h0)
    have h4 : f 74 = 1 := (colors2 _).resolve_left (forbid1 e186 h1 h0)
    have h5 : f 44 = 0 := (colors2 _).resolve_right (forbid0 e159 h3 h4)
    have h6 : f 19 = 1 := (colors2 _).resolve_left (forbid0 e99 h5 h1)
    rcases colors2 (f 12) with h9 | h10
    ·
      have h11 : f 28 = 1 := (colors2 _).resolve_left (forbid1 e60 h9 h5)
      have h12 : f 76 = 1 := (colors2 _).resolve_left (forbid2 e62 h9 h5)
      have h13 : f 126 = 1 := (colors2 _).resolve_left (forbid2 e65 h9 h1)
      have h14 : f 37 = 0 := (colors2 _).resolve_right (forbid2 e97 h6 h11)
      have h15 : f 77 = 0 := (colors2 _).resolve_right (forbid1 e126 h11 h13)
      have h16 : f 42 = 0 := (colors2 _).resolve_right (forbid0 e149 h3 h12)
      have h18 : f 5 = 1 := (colors2 _).resolve_left (forbid0 e34 h14 h1)
      have h21 : f 81 = 1 := (colors2 _).resolve_left (forbid2 e193 h15 h0)
      have h24 : f 43 = 1 := (colors2 _).resolve_left (forbid1 e148 h16 h5)
      exact e36 ⟨h18.trans h24.symm, h24.trans h21.symm⟩
    ·
      have h28 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e27 h10 h6)
      have h29 : f 43 = 0 := (colors2 _).resolve_right (forbid1 e61 h10 h4)
      have h34 : f 37 = 1 := (colors2 _).resolve_left (forbid1 e34 h28 h1)
      have h36 : f 81 = 1 := (colors2 _).resolve_left (forbid2 e36 h28 h29)
      exact e141 ⟨h34.trans h3.symm, h3.trans h36.symm⟩
  ·
    rcases colors2 (f 121) with h56 | h57
    ·
      have h58 : f 37 = 1 := (colors2 _).resolve_left (forbid0 e144 h0 h56)
      have h59 : f 100 = 1 := (colors2 _).resolve_left (forbid1 e197 h0 h56)
      have h60 : f 5 = 0 := (colors2 _).resolve_right (forbid0 e34 h58 h2)
      have h61 : f 42 = 1 := (colors2 _).resolve_left (forbid1 e35 h60 h0)
      have h62 : f 63 = 1 := (colors2 _).resolve_left (forbid1 e37 h60 h56)
      have h63 : f 21 = 0 := (colors2 _).resolve_right (forbid0 e105 h61 h62)
      have h65 : f 137 = 0 := (colors2 _).resolve_right (forbid2 e177 h62 h59)
      exact e108 ⟨h63.trans h0.symm, h0.trans h65.symm⟩
    ·
      have h68 : f 17 = 0 := (colors2 _).resolve_right (forbid0 e94 h2 h57)
      have h69 : f 141 = 1 := (colors2 _).resolve_left (forbid2 e96 h68 h0)
      rcases colors2 (f 77) with h70 | h71
      ·
        have h72 : f 137 = 1 := (colors2 _).resolve_left (forbid2 e95 h68 h70)
        have h73 : f 81 = 1 := (colors2 _).resolve_left (forbid2 e193 h70 h0)
        have h75 : f 109 = 0 := (colors2 _).resolve_right (forbid1 e200 h73 h72)
        have h77 : f 139 = 0 := (colors2 _).resolve_right (forbid1 e243 h72 h69)
        exact e198 ⟨h0.trans h75.symm, h75.trans h77.symm⟩
      ·
        have h82 : f 13 = 0 := (colors2 _).resolve_right (forbid0 e77 h71 h69)
        have h84 : f 61 = 0 := (colors2 _).resolve_right (forbid0 e171 h2 h71)
        have h85 : f 109 = 0 := (colors2 _).resolve_right (forbid1 e195 h71 h69)
        exact e73 ⟨h82.trans h84.symm, h84.trans h85.symm⟩

theorem chromatic141 : Exact support141 3 :=
  exact_succ (k := 2) upper141 lower141
theorem first_class_size141 : (support141.filter (fun x => coloring141 x = 0)).card = 27 := by decide

#print axioms chromatic141
#print axioms first_class_size141

def support142 : Finset ℕ := ([1, 2, 3, 5, 6, 8, 9, 10, 16, 17, 18, 20, 21, 27, 28, 29, 31, 32, 34, 35, 40, 55, 56, 57, 61, 62, 64, 65, 66, 72, 73, 74, 76, 77, 79, 99, 100, 102, 106, 107, 109, 110, 111, 115, 116, 122, 124, 126, 127, 129, 130, 131, 135, 137, 138, 140, 141, 142] : List ℕ).toFinset

def coloring142 (x : ℕ) : Fin 3 :=
  if (0x3406c0086408000010016180010098320520 : ℕ).testBit x then 0 else
  if (0x28004100050000083000200000500010046 : ℕ).testBit x then 1 else 2

theorem upper142 : Colorable support142 3 :=
  Or.inr ⟨coloring142, by decide⟩

theorem lower142 : ¬ Colorable support142 2 := by
  apply noTwo_of_fixed 72 (by decide)
  intro f hf h0
  have e37 : ¬ (f 3 = f 40 ∧ f 40 = f 77) :=
    hf 3 (by decide) 40 (by decide) (by decide) (by decide)
  have e43 : ¬ (f 3 = f 72 ∧ f 72 = f 141) :=
    hf 3 (by decide) 72 (by decide) (by decide) (by decide)
  have e54 : ¬ (f 6 = f 8 ∧ f 8 = f 10) :=
    hf 6 (by decide) 8 (by decide) (by decide) (by decide)
  have e59 : ¬ (f 6 = f 35 ∧ f 35 = f 64) :=
    hf 6 (by decide) 35 (by decide) (by decide) (by decide)
  have e60 : ¬ (f 6 = f 40 ∧ f 40 = f 74) :=
    hf 6 (by decide) 40 (by decide) (by decide) (by decide)
  have e61 : ¬ (f 6 = f 56 ∧ f 56 = f 106) :=
    hf 6 (by decide) 56 (by decide) (by decide) (by decide)
  have e66 : ¬ (f 6 = f 72 ∧ f 72 = f 138) :=
    hf 6 (by decide) 72 (by decide) (by decide) (by decide)
  have e67 : ¬ (f 6 = f 73 ∧ f 73 = f 140) :=
    hf 6 (by decide) 73 (by decide) (by decide) (by decide)
  have e68 : ¬ (f 6 = f 74 ∧ f 74 = f 142) :=
    hf 6 (by decide) 74 (by decide) (by decide) (by decide)
  have e82 : ¬ (f 8 = f 74 ∧ f 74 = f 140) :=
    hf 8 (by decide) 74 (by decide) (by decide) (by decide)
  have e94 : ¬ (f 10 = f 74 ∧ f 74 = f 138) :=
    hf 10 (by decide) 74 (by decide) (by decide) (by decide)
  have e162 : ¬ (f 35 = f 56 ∧ f 56 = f 77) :=
    hf 35 (by decide) 56 (by decide) (by decide) (by decide)
  have e164 : ¬ (f 35 = f 72 ∧ f 72 = f 109) :=
    hf 35 (by decide) 72 (by decide) (by decide) (by decide)
  have e166 : ¬ (f 40 = f 56 ∧ f 56 = f 72) :=
    hf 40 (by decide) 56 (by decide) (by decide) (by decide)
  have e168 : ¬ (f 40 = f 73 ∧ f 73 = f 106) :=
    hf 40 (by decide) 73 (by decide) (by decide) (by decide)
  have e174 : ¬ (f 56 = f 64 ∧ f 64 = f 72) :=
    hf 56 (by decide) 64 (by decide) (by decide) (by decide)
  have e191 : ¬ (f 72 = f 73 ∧ f 73 = f 74) :=
    hf 72 (by decide) 73 (by decide) (by decide) (by decide)
  have e194 : ¬ (f 72 = f 106 ∧ f 106 = f 140) :=
    hf 72 (by decide) 106 (by decide) (by decide) (by decide)
  have e203 : ¬ (f 74 = f 106 ∧ f 106 = f 138) :=
    hf 74 (by decide) 106 (by decide) (by decide) (by decide)
  have e212 : ¬ (f 77 = f 109 ∧ f 109 = f 141) :=
    hf 77 (by decide) 109 (by decide) (by decide) (by decide)
  have e255 : ¬ (f 138 = f 140 ∧ f 140 = f 142) :=
    hf 138 (by decide) 140 (by decide) (by decide) (by decide)
  rcases colors2 (f 56) with h1 | h2
  ·
    have h3 : f 40 = 1 := (colors2 _).resolve_left (forbid0 e166 h1 h0)
    have h4 : f 64 = 1 := (colors2 _).resolve_left (forbid1 e174 h1 h0)
    rcases colors2 (f 6) with h6 | h7
    ·
      have h9 : f 106 = 1 := (colors2 _).resolve_left (forbid2 e61 h6 h1)
      have h10 : f 138 = 1 := (colors2 _).resolve_left (forbid2 e66 h6 h0)
      have h11 : f 73 = 0 := (colors2 _).resolve_right (forbid1 e168 h3 h9)
      have h12 : f 74 = 0 := (colors2 _).resolve_right (forbid0 e203 h9 h10)
      exact e191 ⟨h0.trans h11.symm, h11.trans h12.symm⟩
    ·
      have h16 : f 35 = 0 := (colors2 _).resolve_right (forbid1 e59 h7 h4)
      have h19 : f 77 = 1 := (colors2 _).resolve_left (forbid2 e162 h16 h1)
      have h20 : f 109 = 1 := (colors2 _).resolve_left (forbid2 e164 h16 h0)
      have h24 : f 3 = 0 := (colors2 _).resolve_right (forbid0 e37 h3 h19)
      have h25 : f 141 = 0 := (colors2 _).resolve_right (forbid2 e212 h19 h20)
      exact e43 ⟨h24.trans h0.symm, h0.trans h25.symm⟩
  ·
    rcases colors2 (f 6) with h39 | h40
    ·
      have h41 : f 138 = 1 := (colors2 _).resolve_left (forbid2 e66 h39 h0)
      rcases colors2 (f 74) with h42 | h43
      ·
        have h44 : f 40 = 1 := (colors2 _).resolve_left (forbid1 e60 h39 h42)
        have h45 : f 142 = 1 := (colors2 _).resolve_left (forbid2 e68 h39 h42)
        have h46 : f 73 = 1 := (colors2 _).resolve_left (forbid1 e191 h0 h42)
        have h48 : f 106 = 0 := (colors2 _).resolve_right (forbid2 e168 h44 h46)
        have h52 : f 140 = 0 := (colors2 _).resolve_right (forbid1 e255 h41 h45)
        exact e194 ⟨h0.trans h48.symm, h48.trans h52.symm⟩
      ·
        have h58 : f 10 = 0 := (colors2 _).resolve_right (forbid0 e94 h43 h41)
        have h60 : f 106 = 0 := (colors2 _).resolve_right (forbid1 e203 h43 h41)
        have h62 : f 8 = 1 := (colors2 _).resolve_left (forbid1 e54 h39 h58)
        have h65 : f 140 = 1 := (colors2 _).resolve_left (forbid2 e194 h0 h60)
        exact e82 ⟨h62.trans h43.symm, h43.trans h65.symm⟩
    ·
      have h73 : f 106 = 0 := (colors2 _).resolve_right (forbid2 e61 h40 h2)
      have h74 : f 140 = 1 := (colors2 _).resolve_left (forbid2 e194 h0 h73)
      have h75 : f 73 = 0 := (colors2 _).resolve_right (forbid1 e67 h40 h74)
      have h77 : f 40 = 1 := (colors2 _).resolve_left (forbid0 e168 h75 h73)
      have h78 : f 74 = 1 := (colors2 _).resolve_left (forbid2 e191 h0 h75)
      exact e60 ⟨h40.trans h77.symm, h77.trans h78.symm⟩

theorem chromatic142 : Exact support142 3 :=
  exact_succ (k := 2) upper142 lower142
theorem first_class_size142 : (support142.filter (fun x => coloring142 x = 0)).card = 28 := by decide

#print axioms chromatic142
#print axioms first_class_size142

end ThreeAPColor.Published
