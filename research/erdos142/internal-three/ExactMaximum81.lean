import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

/-!
# Exact maximum on the published 37-site support for N = 81

The theorem at the end identifies 19 as the greatest cardinality of a three-term-progression-free subset. Each of the 559 finite search states is justified by a separate Lean theorem. A split conditions on the inclusion of one site. A leaf partitions some sites into disjoint triples or cliques and counts how many may be chosen.
-/


namespace IndependenceCertificate

open Finset

/-- Checking only first and second terms keeps the condition finitely decidable. -/
def Free (T : Finset ℕ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a < b → b + (b - a) ∉ T

instance (T : Finset ℕ) : Decidable (Free T) := by unfold Free; infer_instance

def Upper (S : Finset ℕ) (m : ℕ) : Prop :=
  ∀ T ⊆ S, Free T → T.card ≤ m

def edge (a d : ℕ) : Finset ℕ := {a, a + d, a + 2 * d}

theorem missing {T : Finset ℕ} (hf : Free T) (a d : ℕ) (hd : 0 < d) :
    a ∉ T ∨ a + d ∉ T ∨ a + 2 * d ∉ T := by
  by_cases ha : a ∈ T
  · by_cases hb : a + d ∈ T
    · have hc := hf a ha (a + d) hb (by omega)
      exact Or.inr (Or.inr (by simpa only [show a + d + (a + d - a) = a + 2 * d by omega] using hc))
    · exact Or.inr (Or.inl hb)
  · exact Or.inl ha

theorem free_iff_no_progression (T : Finset ℕ) :
    Free T ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 3, a + i * d ∈ T := by
  constructor
  · rintro hf ⟨a, d, hd, h⟩
    have h₀ : a ∈ T := by simpa using h 0 (by decide)
    have h₁ : a + d ∈ T := by simpa using h 1 (by decide)
    have h₂ := h 2 (by decide)
    rcases missing hf a d hd with hn | hn | hn <;> contradiction
  · intro hn a ha b hb hab hc
    apply hn
    refine ⟨a, b - a, by omega, fun i hi ↦ ?_⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simpa using ha
    · rwa [show a + 1 * (b - a) = b by omega]
    · rwa [show a + 2 * (b - a) = b + (b - a) by omega]

theorem free_mono {S T : Finset ℕ} (hST : S ⊆ T) (hf : Free T) : Free S :=
  fun a ha b hb hab hbad ↦ hf a (hST ha) b (hST hb) hab (hST hbad)

theorem edge_cap {T : Finset ℕ} (hf : Free T) (a d : ℕ) (hd : 0 < d) :
    (T ∩ edge a d).card ≤ 2 := by
  have hcard : (edge a d).card = 3 :=
    Finset.card_triple_eq_three_iff.mpr ⟨by omega, by omega, by omega⟩
  have hmiss : ¬ edge a d ⊆ T := by
    intro hsub
    have h₀ := hsub (show a ∈ edge a d by simp [edge])
    have h₁ := hsub (show a + d ∈ edge a d by simp [edge])
    have h₂ := hsub (show a + 2 * d ∈ edge a d by simp [edge])
    rcases missing hf a d hd with hn | hn | hn <;> contradiction
  by_contra! hbig
  have he : T ∩ edge a d = edge a d :=
    Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
  exact hmiss (he ▸ (inter_subset_left : T ∩ edge a d ⊆ T))

inductive Cert where
  | leaf (packing : List (ℕ × ℕ))
  | split (a d : ℕ) (left middle right : Cert)

/-- Peeling each checked, disjoint progression consumes at most two selected vertices. -/
def pack : List (ℕ × ℕ) → Finset ℕ → ℕ → Bool
  | [], S, m => decide (S.card ≤ m)
  | (a, d) :: tail, S, m =>
    decide (0 < d ∧ edge a d ⊆ S ∧ 2 ≤ m) && pack tail (S \ edge a d) (m - 2)

/-- All child supports are recomputed from the parent. -/
def verify : Cert → Finset ℕ → ℕ → Bool
  | .leaf packing, S, m => pack packing S m
  | .split a d left middle right, S, m =>
    decide (0 < d ∧ edge a d ⊆ S) &&
      (verify left (S.erase a) m &&
      (verify middle (S.erase (a + d)) m && verify right (S.erase (a + 2 * d)) m))

theorem pack_sound (l : List (ℕ × ℕ)) (S : Finset ℕ) (m : ℕ) :
    pack l S m = true → Upper S m := by
  induction l generalizing S m with
  | nil =>
    intro h T hT _
    exact (card_le_card hT).trans (of_decide_eq_true h)
  | cons p tail ih =>
    rcases p with ⟨a, d⟩
    intro h T hT hf
    simp only [pack, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd, _, hm⟩, htail⟩ := h
    have hrest := ih (S \ edge a d) (m - 2) htail (T \ edge a d)
      (Finset.sdiff_subset_sdiff hT (Subset.rfl)) (free_mono sdiff_subset hf)
    have hpart := edge_cap hf a d hd
    have htotal := card_sdiff_add_card_inter T (edge a d)
    omega

/-- Named child bounds can be reused when distinct paths reach the same remaining support. -/
theorem split_upper {S : Finset ℕ} {a d m : ℕ} (hd : 0 < d)
    (left : Upper (S.erase a) m) (middle : Upper (S.erase (a + d)) m)
    (right : Upper (S.erase (a + 2 * d)) m) : Upper S m := by
  intro T hT hf
  rcases missing hf a d hd with h₀ | h₁ | h₂
  · exact left T (subset_erase.mpr ⟨hT, h₀⟩) hf
  · exact middle T (subset_erase.mpr ⟨hT, h₁⟩) hf
  · exact right T (subset_erase.mpr ⟨hT, h₂⟩) hf

theorem verify_sound (tree : Cert) (S : Finset ℕ) (m : ℕ) :
    verify tree S m = true → Upper S m := by
  induction tree generalizing S m with
  | leaf l => exact pack_sound l S m
  | split a d l c r il ic ir =>
    intro h
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd, _⟩, hl, hc, hr⟩ := h
    exact split_upper hd (il _ m hl) (ic _ m hc) (ir _ m hr)

def lowerCheck (S W : Finset ℕ) (m : ℕ) : Bool :=
  decide (W ⊆ S ∧ Free W ∧ W.card = m)

/-- A successful pair of finite checks exhibits and certifies a maximum. -/
theorem certified_maximum (tree : Cert) (S W : Finset ℕ) (m : ℕ)
    (hW : lowerCheck S W m = true) (hupper : verify tree S m = true) :
    W ⊆ S ∧ Free W ∧ W.card = m ∧ Upper S m := by
  obtain ⟨hsub, hf, hm⟩ : W ⊆ S ∧ Free W ∧ W.card = m := of_decide_eq_true hW
  exact ⟨hsub, hf, hm, verify_sound tree S m hupper⟩

end IndependenceCertificate

namespace IndependenceCertificate

open Finset

/-- An extension may use vertices in S and has to remain compatible with the mandatory F. -/
def ForcedUpper (F S : Finset ℕ) (m : ℕ) : Prop :=
  ∀ T ⊆ S, Free (F ∪ T) → T.card ≤ m

theorem triple_subset {T : Finset ℕ} {a b c : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :
    ({a, b, c} : Finset ℕ) ⊆ T := by
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

def Clique (F C : Finset ℕ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ∃ f ∈ F, ¬ Free {u, v, f}

instance (F C : Finset ℕ) : Decidable (Clique F C) := by unfold Clique; infer_instance

theorem clique_cap {F C T : Finset ℕ} (hcl : Clique F C) (hf : Free (F ∪ T)) :
    (T ∩ C).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  by_contra hne
  obtain ⟨ut, uc⟩ := mem_inter.mp hu
  obtain ⟨vt, vc⟩ := mem_inter.mp hv
  obtain ⟨f, ff, hbad⟩ := hcl u uc v vc hne
  exact hbad (free_mono (triple_subset (mem_union_right _ ut) (mem_union_right _ vt)
    (mem_union_left _ ff)) hf)

def packForced (F : Finset ℕ) (triples : List (ℕ × ℕ)) :
    List (List ℕ) → Finset ℕ → ℕ → Bool
  | [], S, m => pack triples S m
  | group :: rest, S, m =>
    decide (Clique F group.toFinset ∧ group.toFinset ⊆ S ∧ 1 ≤ m) &&
      packForced F triples rest (S \ group.toFinset) (m - 1)

theorem packForced_sound (F : Finset ℕ) (triples : List (ℕ × ℕ)) (groups : List (List ℕ))
    (S : Finset ℕ) (m : ℕ) : packForced F triples groups S m = true → ForcedUpper F S m := by
  induction groups generalizing S m with
  | nil =>
    intro h T ht hf
    exact pack_sound triples S m h T ht (free_mono subset_union_right hf)
  | cons group rest ih =>
    intro h T ht hf
    simp only [packForced, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hcl, _, hm⟩, hrest⟩ := h
    have hless : F ∪ (T \ group.toFinset) ⊆ F ∪ T := by
      intro z hz
      rcases mem_union.mp hz with hF | hT
      · exact mem_union_left _ hF
      · exact mem_union_right _ (mem_sdiff.mp hT).1
    have hleft := ih (S \ group.toFinset) (m - 1) hrest (T \ group.toFinset)
      (Finset.sdiff_subset_sdiff ht Subset.rfl) (free_mono hless hf)
    have hright := clique_cap hcl hf
    have hsum := card_sdiff_add_card_inter T group.toFinset
    omega

/-- A removal (z,f,g) exhibits an actual forbidden triple with f and g mandatory. -/
def Justified (F : Finset ℕ) (cuts : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ c ∈ cuts, c.2.1 ∈ F ∧ c.2.2 ∈ F ∧ ¬ Free {c.1, c.2.1, c.2.2}

instance (F : Finset ℕ) (cuts : List (ℕ × ℕ × ℕ)) : Decidable (Justified F cuts) := by
  unfold Justified; infer_instance

def afterCuts (S : Finset ℕ) (cuts : List (ℕ × ℕ × ℕ)) :=
  S \ (cuts.map Prod.fst).toFinset

theorem cuts_sound {F S T : Finset ℕ} {cuts : List (ℕ × ℕ × ℕ)}
    (hc : Justified F cuts) (ht : T ⊆ S) (hf : Free (F ∪ T)) : T ⊆ afterCuts S cuts := by
  intro z hz
  refine mem_sdiff.mpr ⟨ht hz, ?_⟩
  intro hd
  obtain ⟨c, hmem, hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  obtain ⟨hfirst, hlast, hbad⟩ := hc c hmem
  have hroot : c.1 ∈ T := hEq.symm ▸ hz
  exact hbad (free_mono (triple_subset (mem_union_right _ hroot)
    (mem_union_left _ hfirst) (mem_union_left _ hlast)) hf)

inductive ForcedCert where
  | impossible
  | leaf (cliques : List (List ℕ)) (triples : List (ℕ × ℕ))
  | split (v : ℕ) (cuts : List (ℕ × ℕ × ℕ)) (withoutV withV : ForcedCert)

def verifyForced : ForcedCert → Finset ℕ → Finset ℕ → ℕ → Bool
  | .impossible, F, _, _ => decide (¬ Free F)
  | .leaf groups triples, F, S, m => packForced F triples groups S m
  | .split v cuts withoutV withV, F, S, m =>
    decide (v ∈ S ∧ v ∉ F ∧ Justified (insert v F) cuts) &&
      (verifyForced withoutV F (S.erase v) m &&
       verifyForced withV (insert v F) (afterCuts S cuts) m)

theorem verifyForced_sound (tree : ForcedCert) (F S : Finset ℕ) (m : ℕ) :
    verifyForced tree F S m = true → ForcedUpper F S m := by
  induction tree generalizing F S m with
  | impossible =>
    intro h T _ hf
    exact False.elim ((of_decide_eq_true h : ¬ Free F) (free_mono subset_union_left hf))
  | leaf groups triples => exact packForced_sound F triples groups S m
  | split v cuts withoutV withV ih₀ ih₁ =>
    intro h T ht hf
    simp only [verifyForced, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, _, hc⟩, h₀, h₁⟩ := h
    by_cases hv : v ∈ T
    · have hs : insert v F ∪ T ⊆ F ∪ T := by
        intro z hz
        rcases mem_union.mp hz with hz | hz
        · rcases mem_insert.mp hz with rfl | hz
          · exact mem_union_right _ hv
          · exact mem_union_left _ hz
        · exact mem_union_right _ hz
      have hf' := free_mono hs hf
      exact ih₁ _ _ m h₁ T (cuts_sound hc ht hf') hf'
    · exact ih₀ _ _ m h₀ T (subset_erase.mpr ⟨ht, hv⟩) hf

theorem forced_upper (tree : ForcedCert) (S : Finset ℕ) (m : ℕ)
    (h : verifyForced tree ∅ S m = true) : Upper S m := by
  intro T ht hf
  exact verifyForced_sound tree ∅ S m h T ht (by simpa using hf)

end IndependenceCertificate

namespace IndependenceCertificate

open Finset

/-- One of the three points is the midpoint of the other two. -/
def QuickTriple (a b c : ℕ) : Prop :=
  a ≠ b ∧ (a + b = 2 * c ∨ a + c = 2 * b ∨ b + c = 2 * a)

instance (a b c : ℕ) : Decidable (QuickTriple a b c) := by
  unfold QuickTriple
  infer_instance

private theorem equal_endpoints {T : Finset ℕ} (ht : Free T) {x y z : ℕ}
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (hs : x + z = 2 * y) : x = z := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hn := ht x hx y hy (by omega)
    apply hn
    rwa [show y + (y - x) = z by omega]
  · have hn := ht z hz y hy (by omega)
    apply hn
    rwa [show y + (y - z) = x by omega]

theorem quickTriple_sound {a b c : ℕ} (h : QuickTriple a b c) :
    ¬ Free {a, b, c} := by
  intro hf
  have ha : a ∈ ({a, b, c} : Finset ℕ) := by simp
  have hb : b ∈ ({a, b, c} : Finset ℕ) := by simp
  have hc : c ∈ ({a, b, c} : Finset ℕ) := by simp
  obtain ⟨hab, h | h | h⟩ := h
  · exact hab (equal_endpoints hf ha hc hb h)
  · have he := equal_endpoints hf ha hb hc h
    omega
  · have he := equal_endpoints hf hb ha hc h
    omega

def QuickCuts (F : Finset ℕ) (cuts : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ c ∈ cuts, c.2.1 ∈ F ∧ c.2.2 ∈ F ∧ QuickTriple c.1 c.2.1 c.2.2

instance (F : Finset ℕ) (cuts : List (ℕ × ℕ × ℕ)) : Decidable (QuickCuts F cuts) := by
  unfold QuickCuts
  infer_instance

theorem quickCuts_sound {F : Finset ℕ} {cuts : List (ℕ × ℕ × ℕ)}
    (h : QuickCuts F cuts) : Justified F cuts := by
  intro c hc
  obtain ⟨hf, hg, he⟩ := h c hc
  exact ⟨hf, hg, quickTriple_sound he⟩

/-- For ordered u<v, there are only three places for a third point. -/
def QuickPair (F : Finset ℕ) (u v : ℕ) : Prop :=
  2*v-u ∈ F ∨ (v ≤ 2*u ∧ 2*u-v ∈ F) ∨ ((u+v)%2 = 0 ∧ (u+v)/2 ∈ F)

instance (F : Finset ℕ) (u v : ℕ) : Decidable (QuickPair F u v) := by
  unfold QuickPair
  infer_instance

theorem quickPair_sound {F : Finset ℕ} {u v : ℕ} (huv : u < v) (h : QuickPair F u v) :
    ∃ f ∈ F, ¬ Free {u, v, f} := by
  rcases h with h | ⟨hv, h⟩ | ⟨heven, h⟩
  · exact ⟨2*v-u, h, quickTriple_sound ⟨by omega, Or.inr (Or.inl (by omega))⟩⟩
  · exact ⟨2*u-v, h, quickTriple_sound ⟨by omega, Or.inr (Or.inr (by omega))⟩⟩
  · exact ⟨(u+v)/2, h, quickTriple_sound ⟨by omega, Or.inl (by omega)⟩⟩

def QuickClique (F C : Finset ℕ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u < v → QuickPair F u v

instance (F C : Finset ℕ) : Decidable (QuickClique F C) := by
  unfold QuickClique
  infer_instance

theorem quickClique_sound {F C : Finset ℕ} (h : QuickClique F C) : Clique F C := by
  intro u hu v hv hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact quickPair_sound hlt (h u hu v hv hlt)
  · obtain ⟨f, hf, hbad⟩ := quickPair_sound hgt (h v hv u hu hgt)
    refine ⟨f, hf, ?_⟩
    rwa [Finset.insert_comm u v]

def packQuick (F : Finset ℕ) (triples : List (ℕ × ℕ)) : List (List ℕ) → Finset ℕ → ℕ → Bool
  | [], S, m => pack triples S m
  | group :: rest, S, m =>
    decide (QuickClique F group.toFinset ∧ group.toFinset ⊆ S ∧ 1 ≤ m) &&
      packQuick F triples rest (S \ group.toFinset) (m-1)

theorem packQuick_sound (F : Finset ℕ) (triples : List (ℕ × ℕ)) (groups : List (List ℕ))
    (S : Finset ℕ) (m : ℕ) :
    packQuick F triples groups S m = true → packForced F triples groups S m = true := by
  induction groups generalizing S m with
  | nil => exact id
  | cons group rest ih =>
    intro h
    simp only [packQuick, packForced, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨quickClique_sound h.1.1, h.1.2⟩, ih _ _ h.2⟩

theorem forced_leaf_upper (groups : List (List ℕ)) (triples : List (ℕ × ℕ))
    {F S : Finset ℕ} {m : ℕ} (h : packQuick F triples groups S m = true) : ForcedUpper F S m :=
  packForced_sound F triples groups S m (packQuick_sound F triples groups S m h)

/-- Literal child states let a generator emit one independent theorem per node. -/
theorem forced_split_upper (v : ℕ) (cuts : List (ℕ × ℕ × ℕ))
    {F S S₀ F₁ S₁ : Finset ℕ} {m : ℕ}
    (h₀ : S.erase v = S₀) (hf : insert v F = F₁) (h₁ : afterCuts S cuts = S₁)
    (hc : QuickCuts F₁ cuts)
    (left : ForcedUpper F S₀ m) (right : ForcedUpper F₁ S₁ m) : ForcedUpper F S m := by
  subst S₀
  subst F₁
  subst S₁
  intro T ht hfree
  by_cases hv : v ∈ T
  · have hs : insert v F ∪ T ⊆ F ∪ T := by
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · rcases mem_insert.mp hz with rfl | hz
        · exact mem_union_right _ hv
        · exact mem_union_left _ hz
      · exact mem_union_right _ hz
    have hfree' := free_mono hs hfree
    exact right T (cuts_sound (quickCuts_sound hc) ht hfree') hfree'
  · exact left T (subset_erase.mpr ⟨ht, hv⟩) hfree

theorem forced_impossible_upper {F S : Finset ℕ} {m : ℕ} (h : ¬ Free F) : ForcedUpper F S m :=
  fun _ _ hf ↦ False.elim (h (free_mono subset_union_left hf))

theorem upper_of_forced {S : Finset ℕ} {m : ℕ} (h : ForcedUpper ∅ S m) : Upper S m :=
  fun T ht hf ↦ h T ht (by simpa using hf)

end IndependenceCertificate


namespace InternalThree.ForcedN81C19

open IndependenceCertificate

abbrev fs (xs : List ℕ) : Finset ℕ := xs.toFinset

theorem branch {F S S₀ F₁ S₁ : Finset ℕ} {m : ℕ}
    (v : ℕ) (cuts : List (ℕ × ℕ × ℕ))
    (left : ForcedUpper F S₀ m) (right : ForcedUpper F₁ S₁ m)
    (checks : S.erase v = S₀ ∧ insert v F = F₁ ∧ afterCuts S cuts = S₁ ∧ QuickCuts F₁ cuts) :
    ForcedUpper F S m :=
  forced_split_upper v cuts checks.1 checks.2.1 checks.2.2.1 checks.2.2.2 left right

abbrev s0 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,55,57,58,59,62,63,64,72,73,74,76,77,79,81]

theorem n0 : ForcedUpper ∅ s0 19 :=
  forced_leaf_upper [] [(1,2),(2,17),(6,28),(8,8),(55,9),(57,1),(72,2),(77,2)] (by decide)

abbrev s1 := fs [80]

abbrev s2 := fs [1,2,3,5,6,8,15,16,18,19,24,36,55,57,58,59,62,63,64,73,74,76,77,79,80,81]

theorem n1 : ForcedUpper s1 s2 19 :=
  forced_leaf_upper [[36,58],[74,77],[79,81]] [(1,1),(6,9),(55,2),(62,1)] (by decide)

abbrev s3 := fs [34,80]

abbrev s4 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,55,58,59,62,63,64,73,74,76,77,79,80,81]

theorem n2 : ForcedUpper s3 s4 19 :=
  forced_leaf_upper [[2,18],[5,63],[6,62],[36,58],[55,76],[74,77],[79,81]] [] (by decide)

abbrev s5 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,55,57,58,59,62,63,64,73,74,76,77,79,80,81]

theorem n3 : ForcedUpper s1 s5 19 :=
  branch 34 [(57,34,80)] n1 n2 (by decide)

abbrev s6 := fs [72,80]

abbrev s7 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,55,57,58,59,62,63,72,73,74,77,79,80,81]

theorem n4 : ForcedUpper s6 s7 19 :=
  forced_leaf_upper [[34,57],[36,58],[73,74],[79,81]] [(1,1),(6,9),(55,4)] (by decide)

abbrev s8 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n5 : ForcedUpper s1 s8 19 :=
  branch 72 [(64,72,80),(76,72,80)] n3 n4 (by decide)

theorem n6 : ForcedUpper ∅ s8 19 :=
  branch 80 [] n0 n5 (by decide)

abbrev s9 := fs [45]

abbrev s10 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,45,55,57,58,62,63,64,73,74,76,77,79,80,81]

theorem n7 : ForcedUpper s9 s10 19 :=
  forced_leaf_upper [[3,24],[16,74],[62,79],[63,81]] [(1,7),(2,16),(36,22),(55,9)] (by decide)

abbrev s11 := fs [45,59]

abbrev s12 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,45,55,57,58,59,62,63,64,74,76,77,79,80,81]

theorem n8 : ForcedUpper s11 s12 19 :=
  forced_leaf_upper [[3,24],[16,74],[57,58],[62,79],[63,81]] [(1,7),(2,17),(34,21)] (by decide)

abbrev s13 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,45,55,57,58,59,62,63,64,73,74,76,77,79,80,81]

theorem n9 : ForcedUpper s9 s13 19 :=
  branch 59 [(73,45,59)] n7 n8 (by decide)

abbrev s14 := fs [45,72]

abbrev s15 := fs [1,2,3,5,6,8,15,16,19,24,34,36,45,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n10 : ForcedUpper s14 s15 19 :=
  forced_leaf_upper [[3,24],[16,74],[59,73],[62,79],[63,81],[64,80]] [(2,3),(15,21),(34,21)] (by decide)

abbrev s16 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,45,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n11 : ForcedUpper s9 s16 19 :=
  branch 72 [(18,45,72)] n9 n10 (by decide)

theorem n12 : ForcedUpper ∅ s16 19 :=
  branch 45 [] n6 n11 (by decide)

abbrev s17 := fs [42]

abbrev s18 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,42,45,55,58,59,62,63,64,72,73,77,79,80]

theorem n13 : ForcedUpper s17 s18 19 :=
  forced_leaf_upper [[5,79],[6,24]] [(1,7),(2,16),(36,22),(45,14),(62,1)] (by decide)

abbrev s19 := fs [42,74]

abbrev s20 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,42,45,55,59,62,63,64,72,73,74,77,79,80]

theorem n14 : ForcedUpper s19 s20 19 :=
  forced_leaf_upper [[5,79],[6,24],[16,45],[36,55],[72,73],[77,80]] [(62,1)] (by decide)

abbrev s21 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,42,45,55,58,59,62,63,64,72,73,74,77,79,80]

theorem n15 : ForcedUpper s17 s21 19 :=
  branch 74 [(58,42,74)] n13 n14 (by decide)

abbrev s22 := fs [42,57]

abbrev s23 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,42,45,55,57,58,59,62,63,64,73,74,77,79,80]

theorem n16 : ForcedUpper s22 s23 19 :=
  forced_leaf_upper [[5,79],[6,24],[15,36],[34,80],[55,59],[58,74]] [(1,1),(62,1)] (by decide)

abbrev s24 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,42,45,55,57,58,59,62,63,64,72,73,74,77,79,80]

theorem n17 : ForcedUpper s17 s24 19 :=
  branch 57 [(72,42,57)] n15 n16 (by decide)

abbrev s25 := fs [42,81]

abbrev s26 := fs [1,2,5,6,8,15,16,18,19,24,34,36,42,45,55,58,59,62,64,72,73,74,77,80,81]

theorem n18 : ForcedUpper s25 s26 19 :=
  forced_leaf_upper [[6,24],[58,74],[73,77]] [(1,7),(2,16),(64,8)] (by decide)

abbrev s27 := fs [42,57,81]

abbrev s28 := fs [1,2,5,6,8,15,16,18,19,24,34,36,42,45,55,57,58,59,62,64,73,74,77,80,81]

theorem n19 : ForcedUpper s27 s28 19 :=
  forced_leaf_upper [[6,24],[15,36],[34,80],[55,59],[58,74],[73,77]] [] (by decide)

abbrev s29 := fs [1,2,5,6,8,15,16,18,19,24,34,36,42,45,55,57,58,59,62,64,72,73,74,77,80,81]

theorem n20 : ForcedUpper s25 s29 19 :=
  branch 57 [(72,42,57)] n18 n19 (by decide)

abbrev s30 := fs [42,63,81]

abbrev s31 := fs [1,2,5,6,8,15,16,18,19,24,34,36,42,55,57,58,59,62,63,64,73,74,77,80,81]

theorem n21 : ForcedUpper s30 s31 19 :=
  forced_leaf_upper [[5,34],[6,24],[55,59],[58,74],[62,64],[73,77]] [] (by decide)

abbrev s32 := fs [1,2,5,6,8,15,16,18,19,24,34,36,42,45,55,57,58,59,62,63,64,72,73,74,77,80,81]

theorem n22 : ForcedUpper s25 s32 19 :=
  branch 63 [(45,63,81),(72,63,81)] n20 n21 (by decide)

abbrev s33 := fs [42,79,81]

abbrev s34 := fs [1,2,6,8,15,16,18,19,24,34,36,42,45,55,57,58,59,62,63,64,72,73,74,79,81]

theorem n23 : ForcedUpper s33 s34 19 :=
  forced_leaf_upper [[6,24],[45,62],[57,72],[58,74]] [(1,7),(55,4)] (by decide)

abbrev s35 := fs [1,2,5,6,8,15,16,18,19,24,34,36,42,45,55,57,58,59,62,63,64,72,73,74,77,79,80,81]

theorem n24 : ForcedUpper s25 s35 19 :=
  branch 79 [(5,42,79),(77,79,81),(80,79,81)] n22 n23 (by decide)

abbrev s36 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,42,45,55,57,58,59,62,63,64,72,73,74,77,79,80,81]

theorem n25 : ForcedUpper s17 s36 19 :=
  branch 81 [(3,42,81)] n17 n24 (by decide)

abbrev s37 := fs [42,76]

abbrev s38 := fs [1,2,5,6,15,16,18,19,24,36,42,45,55,57,58,62,63,64,73,74,76,77,80,81]

theorem n26 : ForcedUpper s37 s38 19 :=
  forced_leaf_upper [[6,24],[58,74]] [(2,17),(62,1),(73,4)] (by decide)

abbrev s39 := fs [3,42,76]

abbrev s40 := fs [1,2,3,5,6,15,16,18,19,24,36,42,45,55,57,58,62,63,64,73,74,76,77,80]

theorem n27 : ForcedUpper s39 s40 19 :=
  forced_leaf_upper [[1,5],[6,24],[58,74]] [(2,17),(62,1)] (by decide)

abbrev s41 := fs [1,2,3,5,6,15,16,18,19,24,36,42,45,55,57,58,62,63,64,73,74,76,77,80,81]

theorem n28 : ForcedUpper s37 s41 19 :=
  branch 3 [(81,3,42)] n26 n27 (by decide)

abbrev s42 := fs [34,42,76]

abbrev s43 := fs [1,2,3,5,6,15,16,18,19,24,34,36,42,45,57,58,62,63,64,73,74,76,77,80,81]

theorem n29 : ForcedUpper s42 s43 19 :=
  forced_leaf_upper [[2,18],[3,81],[5,63],[6,62],[57,80],[58,74]] [] (by decide)

abbrev s44 := fs [1,2,3,5,6,15,16,18,19,24,34,36,42,45,55,57,58,62,63,64,73,74,76,77,80,81]

theorem n30 : ForcedUpper s37 s44 19 :=
  branch 34 [(55,34,76)] n28 n29 (by decide)

abbrev s45 := fs [42,76,79]

abbrev s46 := fs [1,2,3,6,15,16,18,19,24,34,36,42,45,55,57,58,62,63,64,74,76,77,79,80,81]

theorem n31 : ForcedUpper s45 s46 19 :=
  forced_leaf_upper [[6,24],[34,55],[45,62],[58,74],[77,81]] [(1,1)] (by decide)

abbrev s47 := fs [1,2,3,5,6,15,16,18,19,24,34,36,42,45,55,57,58,62,63,64,73,74,76,77,79,80,81]

theorem n32 : ForcedUpper s37 s47 19 :=
  branch 79 [(5,42,79),(73,76,79)] n30 n31 (by decide)

abbrev s48 := fs [42,72,76]

abbrev s49 := fs [1,2,3,5,6,15,16,18,19,24,34,36,42,45,55,58,62,63,64,72,73,76,77,79,81]

theorem n33 : ForcedUpper s48 s49 19 :=
  forced_leaf_upper [[3,81],[5,79],[6,24],[18,45],[34,55]] [(62,1)] (by decide)

abbrev s50 := fs [1,2,3,5,6,15,16,18,19,24,34,36,42,45,55,57,58,62,63,64,72,73,74,76,77,79,80,81]

theorem n34 : ForcedUpper s37 s50 19 :=
  branch 72 [(57,42,72),(74,72,76),(80,72,76)] n32 n33 (by decide)

abbrev s51 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,42,45,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n35 : ForcedUpper s17 s51 19 :=
  branch 76 [(8,42,76),(59,42,76)] n25 n34 (by decide)

theorem n36 : ForcedUpper ∅ s51 19 :=
  branch 42 [] n12 n35 (by decide)

abbrev s52 := fs [9]

abbrev s53 := fs [1,2,5,6,8,9,15,16,18,19,24,42,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n37 : ForcedUpper s52 s53 19 :=
  forced_leaf_upper [[1,5],[2,16]] [(6,9),(8,34),(57,1),(62,1),(72,1),(77,2)] (by decide)

abbrev s54 := fs [9,45]

abbrev s55 := fs [1,2,5,6,8,9,15,16,18,19,24,42,45,55,57,58,59,62,63,64,72,73,74,76,77,79,80]

theorem n38 : ForcedUpper s54 s55 19 :=
  forced_leaf_upper [[1,5],[2,16],[18,72],[59,73],[62,79]] [(6,9),(8,34),(74,3)] (by decide)

abbrev s56 := fs [1,2,5,6,8,9,15,16,18,19,24,42,45,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n39 : ForcedUpper s52 s56 19 :=
  branch 45 [(81,9,45)] n37 n38 (by decide)

end InternalThree.ForcedN81C19


namespace InternalThree.ForcedN81C19

open IndependenceCertificate

abbrev s57 := fs [9,36]

abbrev s58 := fs [1,2,5,6,8,9,15,16,18,19,24,36,42,45,55,57,58,59,62,64,72,73,74,76,77,79,80,81]

theorem n40 : ForcedUpper s57 s58 19 :=
  forced_leaf_upper [[1,5],[2,19],[8,64],[15,57],[45,81],[55,74],[58,80]] [(6,18),(73,3)] (by decide)

abbrev s59 := fs [1,2,5,6,8,9,15,16,18,19,24,36,42,45,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n41 : ForcedUpper s52 s59 19 :=
  branch 36 [(63,9,36)] n39 n40 (by decide)

abbrev s60 := fs [9,34]

abbrev s61 := fs [1,5,6,8,9,15,16,18,19,24,34,36,42,45,55,57,58,62,64,72,73,74,76,77,79,81]

theorem n42 : ForcedUpper s60 s61 19 :=
  forced_leaf_upper [[1,5],[6,62],[45,81],[55,76]] [(8,8),(15,21),(72,1)] (by decide)

abbrev s62 := fs [9,34,80]

abbrev s63 := fs [1,5,6,8,9,15,16,18,19,24,34,36,42,45,55,58,62,64,72,73,74,76,77,79,80,81]

theorem n43 : ForcedUpper s62 s63 19 :=
  forced_leaf_upper [[1,5],[6,62],[36,58],[45,81],[55,76],[64,72],[74,77]] [] (by decide)

abbrev s64 := fs [1,5,6,8,9,15,16,18,19,24,34,36,42,45,55,57,58,62,64,72,73,74,76,77,79,80,81]

theorem n44 : ForcedUpper s60 s64 19 :=
  branch 80 [(57,34,80)] n42 n43 (by decide)

abbrev s65 := fs [2,9,34]

abbrev s66 := fs [1,2,5,6,8,9,15,19,24,34,36,42,45,55,57,58,62,64,72,73,74,76,77,79,80,81]

theorem n45 : ForcedUpper s65 s66 19 :=
  forced_leaf_upper [[1,5],[6,62],[19,36],[45,81],[55,76],[57,80]] [(72,1)] (by decide)

abbrev s67 := fs [1,2,5,6,8,9,15,16,18,19,24,34,36,42,45,55,57,58,62,64,72,73,74,76,77,79,80,81]

theorem n46 : ForcedUpper s60 s67 19 :=
  branch 2 [(16,2,9),(18,2,34)] n44 n45 (by decide)

abbrev s68 := fs [9,34,63]

abbrev s69 := fs [1,2,6,8,9,15,16,18,19,24,34,42,45,55,57,58,62,63,64,72,73,74,76,77,79,80]

theorem n47 : ForcedUpper s68 s69 19 :=
  forced_leaf_upper [[2,16],[6,62],[55,76],[57,80]] [(1,7),(18,27),(42,16)] (by decide)

abbrev s70 := fs [9,34,63,81]

abbrev s71 := fs [1,2,6,8,9,15,16,18,19,24,34,42,55,57,58,62,63,64,73,74,76,77,79,80,81]

theorem n48 : ForcedUpper s70 s71 19 :=
  forced_leaf_upper [[2,18],[55,76],[57,80],[62,64],[73,77]] [(42,16)] (by decide)

abbrev s72 := fs [1,2,6,8,9,15,16,18,19,24,34,42,45,55,57,58,62,63,64,72,73,74,76,77,79,80,81]

theorem n49 : ForcedUpper s68 s72 19 :=
  branch 81 [(45,9,81),(72,63,81)] n47 n48 (by decide)

abbrev s73 := fs [1,2,5,6,8,9,15,16,18,19,24,34,36,42,45,55,57,58,62,63,64,72,73,74,76,77,79,80,81]

theorem n50 : ForcedUpper s60 s73 19 :=
  branch 63 [(5,34,63),(36,9,63)] n46 n49 (by decide)

abbrev s74 := fs [1,2,5,6,8,9,15,16,18,19,24,34,36,42,45,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n51 : ForcedUpper s52 s74 19 :=
  branch 34 [(59,9,34)] n41 n50 (by decide)

abbrev s75 := fs [3,9]

abbrev s76 := fs [1,3,5,8,9,16,18,19,24,34,36,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n52 : ForcedUpper s75 s76 19 :=
  forced_leaf_upper [[1,5],[34,59],[36,63]] [(8,8),(55,9),(72,2),(77,2)] (by decide)

abbrev s77 := fs [3,9,42]

abbrev s78 := fs [1,3,5,8,9,16,18,19,24,34,36,42,55,57,58,59,62,63,64,72,73,74,76,77,79,80]

theorem n53 : ForcedUpper s77 s78 19 :=
  forced_leaf_upper [[1,5],[8,76],[34,59],[36,63],[57,72],[58,74]] [(55,9)] (by decide)

abbrev s79 := fs [1,3,5,8,9,16,18,19,24,34,36,42,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n54 : ForcedUpper s75 s79 19 :=
  branch 42 [(81,3,42)] n52 n53 (by decide)

abbrev s80 := fs [2,3,9]

abbrev s81 := fs [2,3,5,8,9,18,19,24,34,36,42,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n55 : ForcedUpper s80 s81 19 :=
  forced_leaf_upper [[5,8],[18,34],[19,36],[42,81]] [(57,1),(62,1),(73,3)] (by decide)

abbrev s82 := fs [1,2,3,5,8,9,16,18,19,24,34,36,42,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n56 : ForcedUpper s75 s82 19 :=
  branch 2 [(1,2,3),(16,2,9)] n54 n55 (by decide)

abbrev s83 := fs [3,9,45]

abbrev s84 := fs [1,2,3,5,8,9,16,18,19,34,36,42,45,55,57,58,59,62,63,64,72,73,74,76,77,79,80]

theorem n57 : ForcedUpper s83 s84 19 :=
  forced_leaf_upper [[1,5],[2,16],[18,72],[36,63],[59,73],[62,79]] [(34,21),(74,3)] (by decide)

abbrev s85 := fs [1,2,3,5,8,9,16,18,19,24,34,36,42,45,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n58 : ForcedUpper s75 s85 19 :=
  branch 45 [(24,3,45),(81,9,45)] n56 n57 (by decide)

abbrev s86 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,36,42,45,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n59 : ForcedUpper s52 s86 19 :=
  branch 3 [(6,3,9),(15,3,9)] n51 n58 (by decide)

theorem n60 : ForcedUpper ∅ s86 19 :=
  branch 9 [] n36 n59 (by decide)

abbrev s87 := fs [47]

abbrev s88 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,42,45,47,55,57,58,59,62,64,72,73,74,77,79,80]

theorem n61 : ForcedUpper s87 s88 19 :=
  forced_leaf_upper [[1,24],[15,79],[62,77]] [(2,3),(3,3),(18,27),(34,23),(42,16),(55,9)] (by decide)

abbrev s89 := fs [47,81]

abbrev s90 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,42,45,47,55,57,58,59,62,72,73,74,80,81]

theorem n62 : ForcedUpper s89 s90 19 :=
  forced_leaf_upper [[1,24],[3,42],[9,45]] [(2,3),(6,28),(57,1),(72,1)] (by decide)

abbrev s91 := fs [47,77,81]

abbrev s92 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,42,45,47,55,57,58,59,72,74,77,80,81]

theorem n63 : ForcedUpper s91 s92 19 :=
  forced_leaf_upper [[1,24],[3,42],[9,45],[74,80]] [(2,3),(57,1)] (by decide)

abbrev s93 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,42,45,47,55,57,58,59,62,72,73,74,77,80,81]

theorem n64 : ForcedUpper s89 s93 19 :=
  branch 77 [(62,47,77),(73,77,81)] n62 n63 (by decide)

abbrev s94 := fs [47,79,81]

abbrev s95 := fs [1,2,3,5,6,8,9,16,18,19,24,34,42,45,47,55,57,58,59,62,72,73,74,79,81]

theorem n65 : ForcedUpper s94 s95 19 :=
  forced_leaf_upper [[1,24],[5,42],[45,62]] [(2,16),(3,3),(72,1)] (by decide)

abbrev s96 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,42,45,47,55,57,58,59,62,72,73,74,77,79,80,81]

theorem n66 : ForcedUpper s89 s96 19 :=
  branch 79 [(15,47,79),(77,79,81),(80,79,81)] n64 n65 (by decide)

abbrev s97 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,42,45,47,55,57,58,59,62,64,72,73,74,77,79,80,81]

theorem n67 : ForcedUpper s87 s97 19 :=
  branch 81 [(64,47,81)] n61 n66 (by decide)

abbrev s98 := fs [36,47]

abbrev s99 := fs [1,2,3,5,6,8,9,16,18,19,24,34,36,42,45,47,55,57,59,62,64,72,73,74,77,79,80,81]

theorem n68 : ForcedUpper s98 s99 19 :=
  forced_leaf_upper [[1,24],[2,19],[8,64],[55,74],[62,77]] [(3,3),(5,37),(34,23),(45,14)] (by decide)

abbrev s100 := fs [15,36,47]

abbrev s101 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,36,42,45,47,55,59,62,64,72,73,74,77,80,81]

theorem n69 : ForcedUpper s100 s101 19 :=
  forced_leaf_upper [[1,8],[2,19],[3,9],[6,24],[55,74],[62,77],[64,81]] [(45,14)] (by decide)

abbrev s102 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,36,42,45,47,55,57,59,62,64,72,73,74,77,79,80,81]

theorem n70 : ForcedUpper s98 s102 19 :=
  branch 15 [(57,15,36),(79,15,47)] n68 n69 (by decide)

abbrev s103 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,36,42,45,47,55,57,58,59,62,64,72,73,74,77,79,80,81]

theorem n71 : ForcedUpper s87 s103 19 :=
  branch 36 [(58,36,47)] n67 n70 (by decide)

abbrev s104 := fs [47,76]

abbrev s105 := fs [1,2,3,5,6,8,9,15,16,19,24,34,36,45,47,55,57,58,59,62,64,72,73,74,76,77,79,80,81]

theorem n72 : ForcedUpper s104 s105 19 :=
  forced_leaf_upper [[1,24],[15,79],[34,55],[36,58],[62,77],[64,81],[72,74]] [(2,3),(3,3),(45,14)] (by decide)

abbrev s106 := fs [42,47,76]

abbrev s107 := fs [1,2,3,5,6,9,15,16,19,24,34,36,42,45,47,55,57,58,62,64,72,73,74,76,77,79,80,81]

theorem n73 : ForcedUpper s106 s107 19 :=
  forced_leaf_upper [[1,24],[5,79],[34,55],[36,58],[57,72],[62,77],[64,81]] [(3,3),(16,29)] (by decide)

abbrev s108 := fs [1,2,3,5,6,8,9,15,16,19,24,34,36,42,45,47,55,57,58,59,62,64,72,73,74,76,77,79,80,81]

theorem n74 : ForcedUpper s104 s108 19 :=
  branch 42 [(8,42,76),(59,42,76)] n72 n73 (by decide)

abbrev s109 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,36,42,45,47,55,57,58,59,62,64,72,73,74,76,77,79,80,81]

theorem n75 : ForcedUpper s87 s109 19 :=
  branch 76 [(18,47,76)] n71 n74 (by decide)

abbrev s110 := fs [47,63]

abbrev s111 := fs [2,3,5,6,8,9,15,16,18,19,24,34,42,45,47,57,58,59,63,64,72,73,74,76,77,80]

theorem n76 : ForcedUpper s110 s111 19 :=
  forced_leaf_upper [[5,34],[18,76]] [(3,6),(6,18),(16,29),(57,1),(64,8)] (by decide)

abbrev s112 := fs [1,47,63]

abbrev s113 := fs [1,2,3,5,6,8,9,15,16,18,19,34,42,45,47,57,58,59,63,64,72,73,74,76,77,80]

theorem n77 : ForcedUpper s112 s113 19 :=
  forced_leaf_upper [[2,3],[5,34],[8,15],[18,76]] [(16,29),(57,1),(64,8)] (by decide)

abbrev s114 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,42,45,47,57,58,59,63,64,72,73,74,76,77,80]

theorem n78 : ForcedUpper s110 s114 19 :=
  branch 1 [(24,1,47)] n76 n77 (by decide)

abbrev s115 := fs [47,62,63]

abbrev s116 := fs [1,2,3,5,6,8,9,15,16,18,19,24,42,45,47,57,58,59,62,63,72,73,74,76,80]

theorem n79 : ForcedUpper s115 s116 19 :=
  forced_leaf_upper [[1,24],[18,76]] [(2,3),(3,3),(57,1),(72,1)] (by decide)

end InternalThree.ForcedN81C19


namespace InternalThree.ForcedN81C19

open IndependenceCertificate

abbrev s117 := fs [34,47,62,63]

abbrev s118 := fs [1,2,3,8,9,15,16,18,19,24,34,42,45,47,57,58,59,62,63,72,73,74,76,80]

theorem n80 : ForcedUpper s117 s118 19 :=
  forced_leaf_upper [[1,24],[2,18],[9,59],[57,80]] [(8,34)] (by decide)

abbrev s119 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,42,45,47,57,58,59,62,63,72,73,74,76,80]

theorem n81 : ForcedUpper s115 s119 19 :=
  branch 34 [(5,34,63),(6,34,62)] n79 n80 (by decide)

abbrev s120 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,42,45,47,57,58,59,62,63,64,72,73,74,76,77,80]

theorem n82 : ForcedUpper s110 s120 19 :=
  branch 62 [(64,62,63),(77,47,62)] n78 n81 (by decide)

abbrev s121 := fs [36,47,63]

abbrev s122 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,42,45,47,57,59,62,63,64,72,73,74,76,77,80]

theorem n83 : ForcedUpper s121 s122 19 :=
  forced_leaf_upper [[1,24],[2,19],[5,34],[8,64],[15,57],[18,76],[62,77]] [(72,1)] (by decide)

abbrev s123 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,36,42,45,47,57,58,59,62,63,64,72,73,74,76,77,80]

theorem n84 : ForcedUpper s110 s123 19 :=
  branch 36 [(9,36,63),(58,36,47)] n82 n83 (by decide)

abbrev s124 := fs [47,63,81]

abbrev s125 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,42,47,57,58,59,62,63,73,74,76,77,80,81]

theorem n85 : ForcedUpper s124 s125 19 :=
  forced_leaf_upper [[1,24],[3,42],[5,34],[18,76],[73,77]] [(2,7),(57,1)] (by decide)

abbrev s126 := fs [36,47,63,81]

abbrev s127 := fs [1,2,3,5,6,8,15,16,18,19,24,34,36,42,47,57,59,62,63,73,74,76,77,80,81]

theorem n86 : ForcedUpper s126 s127 19 :=
  forced_leaf_upper [[2,19],[3,42],[5,34],[15,57],[18,76],[73,77]] [] (by decide)

abbrev s128 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,36,42,47,57,58,59,62,63,73,74,76,77,80,81]

theorem n87 : ForcedUpper s124 s128 19 :=
  branch 36 [(9,36,63),(58,36,47)] n85 n86 (by decide)

abbrev s129 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,36,42,45,47,57,58,59,62,63,64,72,73,74,76,77,80,81]

theorem n88 : ForcedUpper s110 s129 19 :=
  branch 81 [(45,63,81),(64,47,81),(72,63,81)] n84 n87 (by decide)

abbrev s130 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,36,42,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n89 : ForcedUpper s87 s130 19 :=
  branch 63 [(55,47,63),(79,47,63)] n75 n88 (by decide)

theorem n90 : ForcedUpper ∅ s130 19 :=
  branch 47 [] n60 n89 (by decide)

abbrev s131 := fs [44]

abbrev s132 := fs [1,2,3,5,6,8,16,18,19,34,36,42,44,45,55,57,58,62,63,64,73,74,76,77,79,81]

theorem n91 : ForcedUpper s131 s132 19 :=
  forced_leaf_upper [] [(1,2),(2,17),(6,28),(8,34),(16,29),(55,9),(77,2)] (by decide)

abbrev s133 := fs [44,47]

abbrev s134 := fs [1,2,3,5,6,8,16,18,19,34,36,42,44,45,47,55,57,58,62,63,64,73,74,76,77,79,81]

theorem n92 : ForcedUpper s133 s134 19 :=
  forced_leaf_upper [[18,76],[36,58],[55,63],[62,77],[64,81]] [(1,1),(5,37),(16,29)] (by decide)

theorem n93 : ForcedUpper s131 s134 19 :=
  branch 47 [] n91 n92 (by decide)

abbrev s135 := fs [15,44]

abbrev s136 := fs [1,2,3,5,6,15,16,18,19,34,36,42,44,45,55,57,58,62,63,64,74,76,77,79,81]

theorem n94 : ForcedUpper s135 s136 19 :=
  forced_leaf_upper [[36,57]] [(1,1),(34,21),(42,16),(62,1),(77,2)] (by decide)

abbrev s137 := fs [8,15,44]

abbrev s138 := fs [2,3,5,6,8,15,16,18,19,34,36,42,44,45,55,57,58,62,63,64,74,76,77,79,81]

theorem n95 : ForcedUpper s137 s138 19 :=
  forced_leaf_upper [[2,5],[36,57],[42,76]] [(6,28),(16,29),(77,2)] (by decide)

abbrev s139 := fs [1,2,3,5,6,8,15,16,18,19,34,36,42,44,45,55,57,58,62,63,64,74,76,77,79,81]

theorem n96 : ForcedUpper s135 s139 19 :=
  branch 8 [(1,8,15)] n94 n95 (by decide)

abbrev s140 := fs [15,44,47]

abbrev s141 := fs [1,2,3,5,6,8,15,16,18,19,34,36,42,44,45,47,55,57,58,62,63,64,74,76,77,81]

theorem n97 : ForcedUpper s140 s141 19 :=
  forced_leaf_upper [[1,8],[18,76],[36,57],[55,63],[62,77],[64,81]] [(42,16)] (by decide)

abbrev s142 := fs [1,2,3,5,6,8,15,16,18,19,34,36,42,44,45,47,55,57,58,62,63,64,74,76,77,79,81]

theorem n98 : ForcedUpper s135 s142 19 :=
  branch 47 [(79,15,47)] n96 n97 (by decide)

abbrev s143 := fs [1,2,3,5,6,8,15,16,18,19,34,36,42,44,45,47,55,57,58,62,63,64,73,74,76,77,79,81]

theorem n99 : ForcedUpper s131 s143 19 :=
  branch 15 [(73,15,44)] n93 n98 (by decide)

abbrev s144 := fs [44,59]

abbrev s145 := fs [1,2,3,5,6,8,15,16,18,19,34,36,42,44,45,47,57,58,59,62,63,64,73,76,77,79,81]

theorem n100 : ForcedUpper s144 s145 19 :=
  forced_leaf_upper [[15,73],[42,76],[57,58]] [(1,2),(2,16),(8,28),(45,18),(47,15)] (by decide)

abbrev s146 := fs [44,55,59]

abbrev s147 := fs [1,2,3,5,6,8,15,16,18,19,34,36,42,44,45,47,55,58,59,62,64,77,79,81]

theorem n101 : ForcedUpper s146 s147 19 :=
  forced_leaf_upper [] [(1,7),(2,17),(5,37),(6,28),(47,17)] (by decide)

abbrev s148 := fs [44,55,59,76]

abbrev s149 := fs [1,2,3,5,6,8,15,16,18,19,36,44,45,47,55,58,59,62,64,76,77,79,81]

theorem n102 : ForcedUpper s148 s149 19 :=
  forced_leaf_upper [[18,47]] [(1,2),(2,17),(77,2)] (by decide)

abbrev s150 := fs [1,2,3,5,6,8,15,16,18,19,34,36,42,44,45,47,55,58,59,62,64,76,77,79,81]

theorem n103 : ForcedUpper s146 s150 19 :=
  branch 76 [(34,55,76),(42,59,76)] n101 n102 (by decide)

abbrev s151 := fs [44,55,59,73]

abbrev s152 := fs [1,2,3,5,6,8,16,18,19,34,36,42,44,47,55,58,59,62,73,76,77,79,81]

theorem n104 : ForcedUpper s151 s152 19 :=
  forced_leaf_upper [[34,76],[77,81]] [(5,37),(36,11)] (by decide)

abbrev s153 := fs [1,2,3,5,6,8,15,16,18,19,34,36,42,44,45,47,55,58,59,62,64,73,76,77,79,81]

theorem n105 : ForcedUpper s146 s153 19 :=
  branch 73 [(15,44,73),(45,59,73),(64,55,73)] n103 n104 (by decide)

abbrev s154 := fs [1,2,3,5,6,8,15,16,18,19,34,36,42,44,45,47,55,57,58,59,62,63,64,73,76,77,79,81]

theorem n106 : ForcedUpper s144 s154 19 :=
  branch 55 [(57,55,59),(63,55,59)] n100 n105 (by decide)

abbrev s155 := fs [1,2,3,5,6,8,15,16,18,19,34,36,42,44,45,47,55,57,58,59,62,63,64,73,74,76,77,79,81]

theorem n107 : ForcedUpper s131 s155 19 :=
  branch 59 [(74,44,59)] n99 n106 (by decide)

abbrev s156 := fs [9,44]

abbrev s157 := fs [1,2,3,5,6,8,9,15,16,18,19,34,36,42,44,45,47,55,57,58,62,63,64,73,74,76,77,81]

theorem n108 : ForcedUpper s156 s157 19 :=
  forced_leaf_upper [[1,5],[2,16],[3,6],[15,73],[36,63],[45,81]] [(34,21),(42,16),(47,15)] (by decide)

abbrev s158 := fs [9,44,59]

abbrev s159 := fs [1,2,3,5,6,8,9,15,16,18,19,36,42,44,45,47,55,57,58,59,62,63,64,73,76,77,81]

theorem n109 : ForcedUpper s158 s159 19 :=
  forced_leaf_upper [[1,5],[2,16],[3,6],[36,63],[42,76],[45,73],[57,58]] [(47,15)] (by decide)

abbrev s160 := fs [1,2,3,5,6,8,9,15,16,18,19,34,36,42,44,45,47,55,57,58,59,62,63,64,73,74,76,77,81]

theorem n110 : ForcedUpper s156 s160 19 :=
  branch 59 [(34,9,59),(74,44,59)] n108 n109 (by decide)

abbrev s161 := fs [1,2,3,5,6,8,9,15,16,18,19,34,36,42,44,45,47,55,57,58,59,62,63,64,73,74,76,77,79,81]

theorem n111 : ForcedUpper s131 s161 19 :=
  branch 9 [(79,9,44)] n107 n110 (by decide)

abbrev s162 := fs [44,80]

abbrev s163 := fs [1,2,3,5,6,9,15,16,18,19,36,42,44,45,47,55,57,58,59,63,64,73,76,77,80,81]

theorem n112 : ForcedUpper s162 s163 19 :=
  forced_leaf_upper [[15,73],[36,58]] [(1,2),(2,7),(18,29),(45,18),(55,2)] (by decide)

abbrev s164 := fs [34,44,80]

abbrev s165 := fs [1,2,3,5,6,9,15,16,18,19,34,36,42,44,45,47,55,58,59,63,64,73,76,77,80,81]

theorem n113 : ForcedUpper s164 s165 19 :=
  forced_leaf_upper [[2,18],[5,63],[9,59],[15,73],[36,58],[55,76]] [(47,17)] (by decide)

abbrev s166 := fs [1,2,3,5,6,9,15,16,18,19,34,36,42,44,45,47,55,57,58,59,63,64,73,76,77,80,81]

theorem n114 : ForcedUpper s162 s166 19 :=
  branch 34 [(57,34,80)] n112 n113 (by decide)

abbrev s167 := fs [44,74,80]

abbrev s168 := fs [1,2,3,5,6,9,15,16,18,19,34,36,42,44,45,47,55,57,58,63,64,73,74,76,80,81]

theorem n115 : ForcedUpper s167 s168 19 :=
  forced_leaf_upper [[15,73],[16,45],[34,57],[36,55],[42,58]] [(3,3),(47,17)] (by decide)

abbrev s169 := fs [1,2,3,5,6,9,15,16,18,19,34,36,42,44,45,47,55,57,58,59,63,64,73,74,76,77,80,81]

theorem n116 : ForcedUpper s162 s169 19 :=
  branch 74 [(59,44,74),(77,74,80)] n114 n115 (by decide)

abbrev s170 := fs [44,79,80]

abbrev s171 := fs [1,2,3,5,6,15,16,18,19,34,36,42,44,45,55,57,58,59,63,64,73,74,76,77,79,80]

theorem n117 : ForcedUpper s170 s171 19 :=
  forced_leaf_upper [[5,42],[15,73],[34,57],[36,58],[74,77]] [(1,1),(55,4)] (by decide)

abbrev s172 := fs [44,47,79,80]

abbrev s173 := fs [1,2,3,5,6,16,18,19,34,36,42,44,45,47,55,57,58,59,64,73,74,76,77,79,80]

theorem n118 : ForcedUpper s172 s173 19 :=
  forced_leaf_upper [[5,42],[18,76],[34,57],[36,58],[74,77]] [(1,1)] (by decide)

abbrev s174 := fs [1,2,3,5,6,15,16,18,19,34,36,42,44,45,47,55,57,58,59,63,64,73,74,76,77,79,80]

theorem n119 : ForcedUpper s170 s174 19 :=
  branch 47 [(15,47,79),(63,47,79)] n117 n118 (by decide)

end InternalThree.ForcedN81C19


namespace InternalThree.ForcedN81C19

open IndependenceCertificate

abbrev s175 := fs [1,2,3,5,6,9,15,16,18,19,34,36,42,44,45,47,55,57,58,59,63,64,73,74,76,77,79,80,81]

theorem n120 : ForcedUpper s162 s175 19 :=
  branch 79 [(9,44,79),(81,79,80)] n116 n119 (by decide)

abbrev s176 := fs [1,2,3,5,6,8,9,15,16,18,19,34,36,42,44,45,47,55,57,58,59,62,63,64,73,74,76,77,79,80,81]

theorem n121 : ForcedUpper s131 s176 19 :=
  branch 80 [(8,44,80),(62,44,80)] n111 n120 (by decide)

abbrev s177 := fs [24,44]

abbrev s178 := fs [1,2,3,5,6,8,16,18,19,24,36,44,55,57,58,59,62,63,73,74,76,77,79,81]

theorem n122 : ForcedUpper s177 s178 19 :=
  forced_leaf_upper [[8,16],[59,74]] [(1,2),(2,17),(73,3)] (by decide)

abbrev s179 := fs [24,44,45]

abbrev s180 := fs [1,2,5,6,8,16,18,19,24,36,44,45,55,57,58,59,62,63,73,74,76,77,79,81]

theorem n123 : ForcedUpper s179 s180 19 :=
  forced_leaf_upper [[8,16],[59,73],[62,79],[63,81]] [(2,17)] (by decide)

abbrev s181 := fs [1,2,3,5,6,8,16,18,19,24,36,44,45,55,57,58,59,62,63,73,74,76,77,79,81]

theorem n124 : ForcedUpper s177 s181 19 :=
  branch 45 [(3,24,45)] n122 n123 (by decide)

abbrev s182 := fs [24,44,47]

abbrev s183 := fs [2,3,5,6,8,16,18,19,24,36,44,45,47,55,57,58,59,62,63,73,74,76,77,79,81]

theorem n125 : ForcedUpper s182 s183 19 :=
  forced_leaf_upper [[3,45],[8,16],[18,76],[36,58],[59,74],[62,77]] [] (by decide)

abbrev s184 := fs [1,2,3,5,6,8,16,18,19,24,36,44,45,47,55,57,58,59,62,63,73,74,76,77,79,81]

theorem n126 : ForcedUpper s177 s184 19 :=
  branch 47 [(1,24,47)] n124 n125 (by decide)

abbrev s185 := fs [24,42,44]

abbrev s186 := fs [1,2,3,5,8,16,18,19,24,36,42,44,45,47,55,57,58,59,62,63,73,74,76,77,79,81]

theorem n127 : ForcedUpper s185 s186 19 :=
  forced_leaf_upper [[1,47],[3,81],[5,79],[8,16],[58,74],[59,76]] [(2,17)] (by decide)

abbrev s187 := fs [1,2,3,5,6,8,16,18,19,24,36,42,44,45,47,55,57,58,59,62,63,73,74,76,77,79,81]

theorem n128 : ForcedUpper s177 s187 19 :=
  branch 42 [(6,24,42)] n126 n127 (by decide)

abbrev s188 := fs [9,24,44]

abbrev s189 := fs [1,2,5,6,8,9,16,18,19,24,36,42,44,45,47,55,57,58,59,62,63,73,74,76,77,81]

theorem n129 : ForcedUpper s188 s189 19 :=
  forced_leaf_upper [[1,5],[2,16],[6,42],[36,63],[45,81],[59,74]] [(47,15)] (by decide)

abbrev s190 := fs [3,9,24,44]

abbrev s191 := fs [1,2,3,5,8,9,16,18,19,24,36,42,44,47,55,57,58,59,62,63,73,74,76,77,81]

theorem n130 : ForcedUpper s190 s191 19 :=
  forced_leaf_upper [[1,5],[8,16],[36,63],[42,81],[59,74]] [(47,15)] (by decide)

abbrev s192 := fs [1,2,3,5,6,8,9,16,18,19,24,36,42,44,45,47,55,57,58,59,62,63,73,74,76,77,81]

theorem n131 : ForcedUpper s188 s192 19 :=
  branch 3 [(6,3,9),(45,3,24)] n129 n130 (by decide)

abbrev s193 := fs [1,2,3,5,6,8,9,16,18,19,24,36,42,44,45,47,55,57,58,59,62,63,73,74,76,77,79,81]

theorem n132 : ForcedUpper s177 s193 19 :=
  branch 9 [(79,9,44)] n128 n131 (by decide)

abbrev s194 := fs [24,44,80]

abbrev s195 := fs [1,2,3,5,6,9,16,18,19,24,36,42,44,45,47,55,57,58,59,63,73,74,76,77,80,81]

theorem n133 : ForcedUpper s194 s195 19 :=
  forced_leaf_upper [[1,47],[3,45],[6,42],[36,58],[74,77]] [(2,7),(55,2)] (by decide)

abbrev s196 := fs [24,44,79,80]

abbrev s197 := fs [1,2,3,5,6,16,18,19,24,36,42,44,45,47,55,57,58,59,63,73,74,76,77,79,80]

theorem n134 : ForcedUpper s196 s197 19 :=
  forced_leaf_upper [[1,47],[3,45],[6,42],[36,58],[73,76],[74,77]] [] (by decide)

abbrev s198 := fs [1,2,3,5,6,9,16,18,19,24,36,42,44,45,47,55,57,58,59,63,73,74,76,77,79,80,81]

theorem n135 : ForcedUpper s194 s198 19 :=
  branch 79 [(9,44,79),(81,79,80)] n133 n134 (by decide)

abbrev s199 := fs [1,2,3,5,6,8,9,16,18,19,24,36,42,44,45,47,55,57,58,59,62,63,73,74,76,77,79,80,81]

theorem n136 : ForcedUpper s177 s199 19 :=
  branch 80 [(8,44,80),(62,44,80)] n132 n135 (by decide)

abbrev s200 := fs [15,24,44]

abbrev s201 := fs [1,2,3,5,15,16,18,19,24,36,42,44,45,55,57,58,62,63,74,76,77,79,80,81]

theorem n137 : ForcedUpper s200 s201 19 :=
  forced_leaf_upper [[3,45],[36,57],[62,80]] [(42,16),(77,2)] (by decide)

abbrev s202 := fs [15,24,44,59]

abbrev s203 := fs [1,2,3,5,15,16,18,19,24,36,42,44,45,55,57,58,59,62,63,76,77,79,80,81]

theorem n138 : ForcedUpper s202 s203 19 :=
  forced_leaf_upper [[3,45],[42,76],[55,63],[57,58],[62,80]] [] (by decide)

abbrev s204 := fs [1,2,3,5,15,16,18,19,24,36,42,44,45,55,57,58,59,62,63,74,76,77,79,80,81]

theorem n139 : ForcedUpper s200 s204 19 :=
  branch 59 [(74,44,59)] n137 n138 (by decide)

abbrev s205 := fs [9,15,24,44]

abbrev s206 := fs [1,2,5,9,15,16,18,19,24,36,42,44,45,55,57,58,59,62,63,74,76,77,80,81]

theorem n140 : ForcedUpper s205 s206 19 :=
  forced_leaf_upper [[1,5],[2,16],[36,57],[45,81],[62,80]] [] (by decide)

abbrev s207 := fs [1,2,3,5,9,15,16,18,19,24,36,42,44,45,55,57,58,59,62,63,74,76,77,79,80,81]

theorem n141 : ForcedUpper s200 s207 19 :=
  branch 9 [(3,9,15),(79,9,44)] n139 n140 (by decide)

abbrev s208 := fs [15,24,44,47]

abbrev s209 := fs [2,3,5,9,15,16,18,19,24,36,42,44,45,47,55,57,58,59,62,63,74,76,77,80,81]

theorem n142 : ForcedUpper s208 s209 19 :=
  forced_leaf_upper [[3,9],[18,76],[36,57],[55,63],[59,74],[62,77]] [] (by decide)

abbrev s210 := fs [1,2,3,5,9,15,16,18,19,24,36,42,44,45,47,55,57,58,59,62,63,74,76,77,79,80,81]

theorem n143 : ForcedUpper s200 s210 19 :=
  branch 47 [(1,24,47),(79,15,47)] n141 n142 (by decide)

abbrev s211 := fs [8,15,24,44]

abbrev s212 := fs [2,3,5,8,9,15,18,19,24,36,42,44,45,47,55,57,58,59,62,63,74,76,77,79,81]

theorem n144 : ForcedUpper s211 s212 19 :=
  forced_leaf_upper [[2,5],[3,45],[9,79],[36,57],[42,76],[59,74]] [] (by decide)

abbrev s213 := fs [1,2,3,5,8,9,15,16,18,19,24,36,42,44,45,47,55,57,58,59,62,63,74,76,77,79,80,81]

theorem n145 : ForcedUpper s200 s213 19 :=
  branch 8 [(1,8,15),(16,8,24),(80,8,44)] n143 n144 (by decide)

abbrev s214 := fs [1,2,3,5,6,8,9,15,16,18,19,24,36,42,44,45,47,55,57,58,59,62,63,73,74,76,77,79,80,81]

theorem n146 : ForcedUpper s177 s214 19 :=
  branch 15 [(6,15,24),(73,15,44)] n136 n145 (by decide)

abbrev s215 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,36,42,44,45,47,55,57,58,59,62,63,64,73,74,76,77,79,80,81]

theorem n147 : ForcedUpper s131 s215 19 :=
  branch 24 [(34,24,44),(64,24,44)] n121 n146 (by decide)

abbrev s216 := fs [44,72]

abbrev s217 := fs [1,2,3,5,6,8,9,15,18,19,24,34,36,42,44,45,47,55,57,59,62,63,64,72,73,74,76,77,79,81]

theorem n148 : ForcedUpper s216 s217 19 :=
  forced_leaf_upper [[9,79],[15,73],[18,45],[24,64],[42,57],[59,74],[63,81]] [(1,2),(2,17),(34,21),(47,15)] (by decide)

abbrev s218 := fs [44,72,80]

abbrev s219 := fs [1,2,3,5,6,9,15,18,19,24,34,36,42,44,45,47,55,57,59,63,72,73,74,77,79,80,81]

theorem n149 : ForcedUpper s218 s219 19 :=
  forced_leaf_upper [[9,79],[15,73],[18,45],[24,34],[42,57],[63,81],[74,77]] [(2,17)] (by decide)

abbrev s220 := fs [1,2,3,5,6,8,9,15,18,19,24,34,36,42,44,45,47,55,57,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n150 : ForcedUpper s216 s220 19 :=
  branch 80 [(8,44,80),(62,44,80),(64,72,80),(76,72,80)] n148 n149 (by decide)

abbrev s221 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,36,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n151 : ForcedUpper s131 s221 19 :=
  branch 72 [(16,44,72),(58,44,72)] n147 n150 (by decide)

theorem n152 : ForcedUpper ∅ s221 19 :=
  branch 44 [] n90 n151 (by decide)

abbrev s222 := fs [35]

abbrev s223 := fs [1,2,5,6,9,15,16,18,19,24,35,36,42,44,45,57,59,62,63,64,72,73,74,76,77,80,81]

theorem n153 : ForcedUpper s222 s223 19 :=
  forced_leaf_upper [[1,18],[6,64]] [(2,7),(15,21),(42,17),(44,18),(45,18),(72,1)] (by decide)

abbrev s224 := fs [35,58]

abbrev s225 := fs [1,2,5,6,9,15,16,18,19,24,35,36,42,44,45,57,58,59,62,63,64,73,74,76,77,80]

theorem n154 : ForcedUpper s224 s225 19 :=
  forced_leaf_upper [[1,18],[6,64],[36,80],[42,74],[57,59]] [(2,7),(15,29)] (by decide)

abbrev s226 := fs [35,58,72]

abbrev s227 := fs [1,2,5,6,9,15,16,18,19,24,35,36,42,45,57,58,59,62,63,64,72,73,76,77,80]

theorem n155 : ForcedUpper s226 s227 19 :=
  forced_leaf_upper [[1,18],[6,64],[42,57],[76,80]] [(2,7),(45,14)] (by decide)

abbrev s228 := fs [35,58,72,74]

abbrev s229 := fs [1,2,5,6,9,15,16,18,19,24,35,36,45,57,58,59,62,63,64,72,74,77,80]

theorem n156 : ForcedUpper s228 s229 19 :=
  forced_leaf_upper [[1,18],[6,64],[16,45],[57,59]] [] (by decide)

abbrev s230 := fs [1,2,5,6,9,15,16,18,19,24,35,36,42,45,57,58,59,62,63,64,72,73,74,76,77,80]

theorem n157 : ForcedUpper s226 s230 19 :=
  branch 74 [(42,58,74),(73,72,74),(76,72,74)] n155 n156 (by decide)

abbrev s231 := fs [1,2,5,6,9,15,16,18,19,24,35,36,42,44,45,57,58,59,62,63,64,72,73,74,76,77,80]

theorem n158 : ForcedUpper s224 s231 19 :=
  branch 72 [(44,58,72)] n154 n157 (by decide)

abbrev s232 := fs [1,2,5,6,9,15,16,18,19,24,35,36,42,44,45,57,58,59,62,63,64,72,73,74,76,77,80,81]

theorem n159 : ForcedUpper s222 s232 19 :=
  branch 58 [(81,35,58)] n153 n158 (by decide)

end InternalThree.ForcedN81C19


namespace InternalThree.ForcedN81C19

open IndependenceCertificate

abbrev s233 := fs [35,47]

abbrev s234 := fs [1,2,5,6,9,15,16,18,19,24,35,36,42,44,45,47,57,58,62,63,64,72,73,74,76,77,80,81]

theorem n160 : ForcedUpper s233 s234 19 :=
  forced_leaf_upper [[1,24],[6,64],[18,76],[36,58],[62,77]] [(2,7),(15,29),(42,15),(45,18)] (by decide)

abbrev s235 := fs [1,2,5,6,9,15,16,18,19,24,35,36,42,44,45,47,57,58,59,62,63,64,72,73,74,76,77,80,81]

theorem n161 : ForcedUpper s222 s235 19 :=
  branch 47 [(59,35,47)] n159 n160 (by decide)

abbrev s236 := fs [34,35]

abbrev s237 := fs [1,2,5,6,9,15,16,18,19,24,34,35,42,44,45,47,57,58,62,63,64,72,73,74,76,77,80,81]

theorem n162 : ForcedUpper s236 s237 19 :=
  forced_leaf_upper [[1,18],[5,63],[6,64],[24,44],[57,80],[58,81]] [(2,7),(47,15),(72,1)] (by decide)

abbrev s238 := fs [34,35,59]

abbrev s239 := fs [1,2,5,6,15,16,18,19,24,34,35,42,44,45,57,58,59,62,63,64,72,73,74,76,77,80,81]

theorem n163 : ForcedUpper s238 s239 19 :=
  forced_leaf_upper [[1,18],[5,63],[6,62],[24,44],[42,76],[45,73],[57,58]] [(74,3)] (by decide)

abbrev s240 := fs [1,2,5,6,9,15,16,18,19,24,34,35,42,44,45,47,57,58,59,62,63,64,72,73,74,76,77,80,81]

theorem n164 : ForcedUpper s236 s240 19 :=
  branch 59 [(9,34,59),(47,35,59)] n162 n163 (by decide)

abbrev s241 := fs [1,2,5,6,9,15,16,18,19,24,34,35,36,42,44,45,47,57,58,59,62,63,64,72,73,74,76,77,80,81]

theorem n165 : ForcedUpper s222 s241 19 :=
  branch 34 [(36,34,35)] n161 n164 (by decide)

abbrev s242 := fs [8,35]

abbrev s243 := fs [2,5,6,8,9,15,16,18,19,24,34,35,42,45,47,57,58,59,63,64,72,73,74,76,77,80,81]

theorem n166 : ForcedUpper s242 s243 19 :=
  forced_leaf_upper [[2,5],[6,64],[16,24],[42,76],[47,59],[58,81]] [(18,27),(34,23)] (by decide)

abbrev s244 := fs [8,35,44]

abbrev s245 := fs [2,5,6,8,9,15,16,18,19,24,34,35,42,44,45,47,57,58,59,63,64,72,73,74,76,77,81]

theorem n167 : ForcedUpper s244 s245 19 :=
  forced_leaf_upper [[2,5],[6,64],[15,73],[16,72],[24,34],[42,76],[47,59],[58,81]] [] (by decide)

abbrev s246 := fs [2,5,6,8,9,15,16,18,19,24,34,35,42,44,45,47,57,58,59,63,64,72,73,74,76,77,80,81]

theorem n168 : ForcedUpper s242 s246 19 :=
  branch 44 [(80,8,44)] n166 n167 (by decide)

abbrev s247 := fs [1,8,35]

abbrev s248 := fs [1,2,5,6,8,9,16,19,24,34,35,42,44,45,47,57,58,59,63,64,72,73,74,76,77,80,81]

theorem n169 : ForcedUpper s247 s248 19 :=
  forced_leaf_upper [[2,5],[6,64],[16,24],[42,76],[44,80],[47,59],[58,81]] [(72,1)] (by decide)

abbrev s249 := fs [1,2,5,6,8,9,15,16,18,19,24,34,35,42,44,45,47,57,58,59,63,64,72,73,74,76,77,80,81]

theorem n170 : ForcedUpper s242 s249 19 :=
  branch 1 [(15,1,8),(18,1,35)] n168 n169 (by decide)

abbrev s250 := fs [8,35,36]

abbrev s251 := fs [1,2,5,6,8,9,15,16,18,19,24,35,36,42,44,45,47,57,58,59,63,72,73,74,76,77,80,81]

theorem n171 : ForcedUpper s250 s251 19 :=
  forced_leaf_upper [[1,18],[2,19],[9,63],[15,57],[16,24],[42,76],[44,80],[47,59],[58,81]] [] (by decide)

abbrev s252 := fs [1,2,5,6,8,9,15,16,18,19,24,34,35,36,42,44,45,47,57,58,59,63,64,72,73,74,76,77,80,81]

theorem n172 : ForcedUpper s242 s252 19 :=
  branch 36 [(34,35,36),(64,8,36)] n170 n171 (by decide)

abbrev s253 := fs [1,2,5,6,8,9,15,16,18,19,24,34,35,36,42,44,45,47,57,58,59,62,63,64,72,73,74,76,77,80,81]

theorem n173 : ForcedUpper s222 s253 19 :=
  branch 8 [(62,8,35)] n165 n172 (by decide)

abbrev s254 := fs [3,35]

abbrev s255 := fs [2,3,5,9,15,16,18,24,35,36,42,44,45,47,57,58,62,63,64,72,73,74,76,77,80]

theorem n174 : ForcedUpper s254 s255 19 :=
  forced_leaf_upper [[9,15],[24,45]] [(18,29),(42,15),(62,1),(74,3)] (by decide)

abbrev s256 := fs [3,35,59]

abbrev s257 := fs [2,3,5,9,15,16,18,24,35,36,42,44,45,57,58,59,62,63,64,72,73,74,76,77,80]

theorem n175 : ForcedUpper s256 s257 19 :=
  forced_leaf_upper [[9,15],[24,45],[42,76],[44,74],[57,58]] [(62,1)] (by decide)

abbrev s258 := fs [2,3,5,9,15,16,18,24,35,36,42,44,45,47,57,58,59,62,63,64,72,73,74,76,77,80]

theorem n176 : ForcedUpper s254 s258 19 :=
  branch 59 [(47,35,59)] n174 n175 (by decide)

abbrev s259 := fs [3,34,35]

abbrev s260 := fs [2,3,5,9,15,16,18,24,34,35,42,44,45,47,57,58,59,62,63,64,72,73,74,76,77,80]

theorem n177 : ForcedUpper s259 s260 19 :=
  forced_leaf_upper [[2,18],[5,63],[9,15],[24,45],[47,59],[57,80]] [(42,16)] (by decide)

abbrev s261 := fs [2,3,5,9,15,16,18,24,34,35,36,42,44,45,47,57,58,59,62,63,64,72,73,74,76,77,80]

theorem n178 : ForcedUpper s254 s261 19 :=
  branch 34 [(36,34,35)] n176 n177 (by decide)

abbrev s262 := fs [3,8,35]

abbrev s263 := fs [2,3,5,8,9,15,16,18,24,34,35,36,42,44,45,47,57,58,59,63,64,72,73,74,76,77,80]

theorem n179 : ForcedUpper s262 s263 19 :=
  forced_leaf_upper [[2,5],[9,15],[16,24],[36,64],[42,76],[44,80],[47,59]] [(72,1)] (by decide)

abbrev s264 := fs [2,3,5,8,9,15,16,18,24,34,35,36,42,44,45,47,57,58,59,62,63,64,72,73,74,76,77,80]

theorem n180 : ForcedUpper s254 s264 19 :=
  branch 8 [(62,8,35)] n178 n179 (by decide)

abbrev s265 := fs [3,6,35]

abbrev s266 := fs [2,3,5,6,8,15,16,18,34,35,36,42,44,45,47,57,58,59,62,63,72,73,74,76,77,80]

theorem n181 : ForcedUpper s265 s266 19 :=
  forced_leaf_upper [[34,62],[47,59]] [(2,3),(15,29),(16,29),(36,22),(42,15)] (by decide)

abbrev s267 := fs [3,6,24,35]

abbrev s268 := fs [2,3,5,6,8,16,18,24,34,35,36,44,47,57,58,59,62,63,72,73,74,76,77,80]

theorem n182 : ForcedUpper s267 s268 19 :=
  forced_leaf_upper [[8,16],[34,36],[47,59]] [(44,18),(72,1)] (by decide)

abbrev s269 := fs [2,3,5,6,8,15,16,18,24,34,35,36,42,44,45,47,57,58,59,62,63,72,73,74,76,77,80]

theorem n183 : ForcedUpper s265 s269 19 :=
  branch 24 [(15,6,24),(42,6,24),(45,3,24)] n181 n182 (by decide)

abbrev s270 := fs [2,3,5,6,8,9,15,16,18,24,34,35,36,42,44,45,47,57,58,59,62,63,64,72,73,74,76,77,80]

theorem n184 : ForcedUpper s254 s270 19 :=
  branch 6 [(9,3,6),(64,6,35)] n180 n183 (by decide)

abbrev s271 := fs [3,35,81]

abbrev s272 := fs [2,3,5,6,8,15,16,18,24,34,35,36,44,47,57,59,62,63,72,73,74,76,77,80,81]

theorem n185 : ForcedUpper s271 s272 19 :=
  forced_leaf_upper [[8,62],[34,36],[47,59],[63,72],[73,77]] [(6,9)] (by decide)

abbrev s273 := fs [3,35,45,81]

abbrev s274 := fs [2,3,5,6,8,15,16,18,34,35,36,44,45,47,57,59,62,72,73,74,76,77,80,81]

theorem n186 : ForcedUpper s273 s274 19 :=
  forced_leaf_upper [[8,62],[16,74],[18,72],[34,36],[47,59]] [] (by decide)

abbrev s275 := fs [2,3,5,6,8,15,16,18,24,34,35,36,44,45,47,57,59,62,63,72,73,74,76,77,80,81]

theorem n187 : ForcedUpper s271 s275 19 :=
  branch 45 [(24,3,45),(63,45,81)] n185 n186 (by decide)

abbrev s276 := fs [3,35,64,81]

abbrev s277 := fs [2,3,5,8,15,16,18,24,34,35,36,44,45,57,59,62,63,64,72,73,74,76,77,80,81]

theorem n188 : ForcedUpper s276 s277 19 :=
  forced_leaf_upper [[8,62],[24,45],[34,36],[63,72],[73,77]] [(44,15)] (by decide)

abbrev s278 := fs [2,3,5,6,8,15,16,18,24,34,35,36,44,45,47,57,59,62,63,64,72,73,74,76,77,80,81]

theorem n189 : ForcedUpper s271 s278 19 :=
  branch 64 [(6,35,64),(47,64,81)] n187 n188 (by decide)

abbrev s279 := fs [3,9,35,81]

abbrev s280 := fs [2,3,5,8,9,16,18,24,34,35,36,44,47,57,59,62,63,64,72,73,74,76,77,80,81]

theorem n190 : ForcedUpper s279 s280 19 :=
  forced_leaf_upper [[2,16],[8,62],[36,63],[47,59],[73,77]] [(72,2)] (by decide)

abbrev s281 := fs [2,3,5,6,8,9,15,16,18,24,34,35,36,44,45,47,57,59,62,63,64,72,73,74,76,77,80,81]

theorem n191 : ForcedUpper s271 s281 19 :=
  branch 9 [(6,3,9),(15,3,9),(45,9,81)] n189 n190 (by decide)

abbrev s282 := fs [2,3,5,6,8,9,15,16,18,24,34,35,36,42,44,45,47,57,58,59,62,63,64,72,73,74,76,77,80,81]

theorem n192 : ForcedUpper s254 s282 19 :=
  branch 81 [(42,3,81),(58,35,81)] n184 n191 (by decide)

abbrev s283 := fs [1,3,35]

abbrev s284 := fs [1,3,6,8,9,15,16,24,34,35,36,42,44,45,47,57,58,59,62,63,64,72,73,74,76,77,80,81]

theorem n193 : ForcedUpper s283 s284 19 :=
  forced_leaf_upper [[6,9],[8,15],[24,47],[34,36],[42,81]] [(16,29),(57,1),(62,1),(72,4)] (by decide)

abbrev s285 := fs [1,2,3,5,6,8,9,15,16,18,24,34,35,36,42,44,45,47,57,58,59,62,63,64,72,73,74,76,77,80,81]

theorem n194 : ForcedUpper s254 s285 19 :=
  branch 1 [(2,1,3),(5,1,3),(18,1,35)] n192 n193 (by decide)

abbrev s286 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,35,36,42,44,45,47,57,58,59,62,63,64,72,73,74,76,77,80,81]

theorem n195 : ForcedUpper s222 s286 19 :=
  branch 3 [(19,3,35)] n173 n194 (by decide)

abbrev s287 := fs [35,79]

abbrev s288 := fs [1,2,5,6,8,9,15,16,18,19,24,34,35,42,45,58,59,63,64,72,73,74,76,77,79,80]

theorem n196 : ForcedUpper s287 s288 19 :=
  forced_leaf_upper [[1,18],[5,42],[6,64],[73,76]] [(8,8),(9,25),(74,3)] (by decide)

abbrev s289 := fs [35,36,79]

abbrev s290 := fs [1,2,5,6,8,9,15,16,18,19,24,35,36,42,45,58,59,63,64,72,73,74,76,77,79,80]

theorem n197 : ForcedUpper s289 s290 19 :=
  forced_leaf_upper [[1,18],[2,19],[5,42],[6,64],[9,63],[58,80],[73,76]] [] (by decide)

abbrev s291 := fs [1,2,5,6,8,9,15,16,18,19,24,34,35,36,42,45,58,59,63,64,72,73,74,76,77,79,80]

theorem n198 : ForcedUpper s287 s291 19 :=
  branch 36 [(34,35,36)] n196 n197 (by decide)

abbrev s292 := fs [3,35,79]

abbrev s293 := fs [1,2,3,5,6,8,9,15,16,18,24,34,35,36,42,45,58,59,63,64,72,73,74,76,77,79,80]

theorem n199 : ForcedUpper s292 s293 19 :=
  forced_leaf_upper [[1,18],[5,42],[6,64],[9,15],[24,45],[34,36],[73,76]] [(74,3)] (by decide)

end InternalThree.ForcedN81C19


namespace InternalThree.ForcedN81C19

open IndependenceCertificate

abbrev s294 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,35,36,42,45,58,59,63,64,72,73,74,76,77,79,80]

theorem n200 : ForcedUpper s287 s294 19 :=
  branch 3 [(19,3,35)] n198 n199 (by decide)

abbrev s295 := fs [35,44,79]

abbrev s296 := fs [1,2,3,5,6,8,15,16,18,19,24,34,35,36,42,44,45,58,59,63,64,72,73,74,76,77,79,80]

theorem n201 : ForcedUpper s295 s296 19 :=
  forced_leaf_upper [[1,18],[3,19],[5,42],[6,64],[8,80],[15,73],[16,72],[34,36],[59,74]] [] (by decide)

abbrev s297 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,35,36,42,44,45,58,59,63,64,72,73,74,76,77,79,80]

theorem n202 : ForcedUpper s287 s297 19 :=
  branch 44 [(9,44,79)] n200 n201 (by decide)

abbrev s298 := fs [35,62,79]

abbrev s299 := fs [1,2,3,5,6,9,15,16,18,19,24,34,35,36,42,44,58,59,62,63,64,72,73,74,76,77,79,80]

theorem n203 : ForcedUpper s298 s299 19 :=
  forced_leaf_upper [[1,18],[3,19],[5,42],[34,36],[44,80],[63,64],[73,76]] [(2,7),(6,9)] (by decide)

abbrev s300 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,35,36,42,44,45,58,59,62,63,64,72,73,74,76,77,79,80]

theorem n204 : ForcedUpper s287 s300 19 :=
  branch 62 [(8,35,62),(45,62,79)] n202 n203 (by decide)

abbrev s301 := fs [35,47,79]

abbrev s302 := fs [1,2,3,5,6,8,9,16,18,19,24,34,35,36,42,44,45,47,58,62,64,72,73,74,76,77,79,80]

theorem n205 : ForcedUpper s301 s302 19 :=
  forced_leaf_upper [[1,18],[3,19],[5,42],[6,64],[9,44],[34,36],[62,77],[73,76]] [(8,8)] (by decide)

abbrev s303 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,35,36,42,44,45,47,58,59,62,63,64,72,73,74,76,77,79,80]

theorem n206 : ForcedUpper s287 s303 19 :=
  branch 47 [(15,47,79),(59,35,47),(63,47,79)] n204 n205 (by decide)

abbrev s304 := fs [35,79,81]

abbrev s305 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,35,36,42,44,45,47,59,62,63,64,72,73,74,76,79,81]

theorem n207 : ForcedUpper s304 s305 19 :=
  forced_leaf_upper [[1,18],[3,19],[5,42],[6,64],[8,62],[9,44],[15,47],[34,36],[63,72],[73,76]] [] (by decide)

abbrev s306 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,35,36,42,44,45,47,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n208 : ForcedUpper s287 s306 19 :=
  branch 81 [(58,35,81),(77,79,81),(80,79,81)] n206 n207 (by decide)

abbrev s307 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,35,36,42,44,45,47,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n209 : ForcedUpper s222 s307 19 :=
  branch 79 [(57,35,79)] n195 n208 (by decide)

abbrev s308 := fs [35,55]

abbrev s309 := fs [1,2,3,5,6,8,9,16,18,19,24,35,36,42,44,47,55,57,58,62,63,64,72,73,74,76,77,79,80,81]

theorem n210 : ForcedUpper s308 s309 19 :=
  forced_leaf_upper [[1,18],[3,19],[8,62],[36,74],[47,63],[57,79],[58,81],[64,73]] [(2,7),(6,18),(72,4)] (by decide)

abbrev s310 := fs [34,35,55]

abbrev s311 := fs [1,2,3,5,6,8,9,16,18,19,24,34,35,42,44,47,55,57,58,62,63,64,72,73,74,77,79,80,81]

theorem n211 : ForcedUpper s310 s311 19 :=
  forced_leaf_upper [[1,18],[3,19],[5,63],[6,64],[8,62],[24,44],[57,79],[58,81]] [(2,7),(72,1)] (by decide)

abbrev s312 := fs [1,2,3,5,6,8,9,16,18,19,24,34,35,36,42,44,47,55,57,58,62,63,64,72,73,74,76,77,79,80,81]

theorem n212 : ForcedUpper s308 s312 19 :=
  branch 34 [(36,34,35),(76,34,55)] n210 n211 (by decide)

abbrev s313 := fs [35,55,59]

abbrev s314 := fs [1,2,5,6,8,9,16,18,19,24,35,36,42,44,55,58,59,62,72,73,76,77,79,80,81]

theorem n213 : ForcedUpper s313 s314 19 :=
  forced_leaf_upper [[1,18],[8,62],[42,76],[58,81]] [(2,17),(16,28)] (by decide)

abbrev s315 := fs [3,35,55,59]

abbrev s316 := fs [1,2,3,5,6,8,9,16,18,24,35,36,42,44,55,58,59,62,72,73,76,77,79,80,81]

theorem n214 : ForcedUpper s315 s316 19 :=
  forced_leaf_upper [[1,18],[6,9],[8,62],[42,76],[58,81]] [(16,28)] (by decide)

abbrev s317 := fs [1,2,3,5,6,8,9,16,18,19,24,35,36,42,44,55,58,59,62,72,73,76,77,79,80,81]

theorem n215 : ForcedUpper s313 s317 19 :=
  branch 3 [(19,3,35)] n213 n214 (by decide)

abbrev s318 := fs [35,55,59,64]

abbrev s319 := fs [1,2,3,5,8,9,16,18,19,24,35,36,42,44,55,58,59,62,64,72,76,77,79,80,81]

theorem n216 : ForcedUpper s318 s319 19 :=
  forced_leaf_upper [[1,18],[3,19],[8,62],[24,44],[42,76],[58,81]] [] (by decide)

abbrev s320 := fs [1,2,3,5,6,8,9,16,18,19,24,35,36,42,44,55,58,59,62,64,72,73,76,77,79,80,81]

theorem n217 : ForcedUpper s313 s320 19 :=
  branch 64 [(6,35,64),(73,55,64)] n215 n216 (by decide)

abbrev s321 := fs [35,55,59,74]

abbrev s322 := fs [1,2,3,5,6,8,9,16,18,19,24,35,42,55,58,59,62,64,72,73,74,76,77,79,80,81]

theorem n218 : ForcedUpper s321 s322 19 :=
  forced_leaf_upper [[1,18],[3,19],[6,64],[8,62],[58,81],[72,73],[77,80]] [] (by decide)

abbrev s323 := fs [1,2,3,5,6,8,9,16,18,19,24,35,36,42,44,55,58,59,62,64,72,73,74,76,77,79,80,81]

theorem n219 : ForcedUpper s313 s323 19 :=
  branch 74 [(36,55,74),(44,59,74)] n217 n218 (by decide)

abbrev s324 := fs [34,35,55,59]

abbrev s325 := fs [1,2,3,5,6,8,16,18,19,24,34,35,42,44,55,58,59,62,64,72,73,74,77,79,80,81]

theorem n220 : ForcedUpper s324 s325 19 :=
  forced_leaf_upper [[1,18],[3,19],[6,62],[24,44],[58,81],[64,73]] [(74,3)] (by decide)

abbrev s326 := fs [1,2,3,5,6,8,9,16,18,19,24,34,35,36,42,44,55,58,59,62,64,72,73,74,76,77,79,80,81]

theorem n221 : ForcedUpper s313 s326 19 :=
  branch 34 [(9,34,59),(36,34,35),(76,34,55)] n219 n220 (by decide)

abbrev s327 := fs [1,2,3,5,6,8,9,16,18,19,24,34,35,36,42,44,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n222 : ForcedUpper s308 s327 19 :=
  branch 59 [(47,35,59),(57,55,59),(63,55,59)] n212 n221 (by decide)

abbrev s328 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,35,36,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n223 : ForcedUpper s222 s328 19 :=
  branch 55 [(15,35,55),(45,35,55)] n209 n222 (by decide)

theorem n224 : ForcedUpper ∅ s328 19 :=
  branch 35 [] n152 n223 (by decide)

abbrev s329 := fs [10]

abbrev s330 := fs [3,5,6,9,10,16,18,19,24,35,44,55,57,58,59,62,63,64,73,74,76,77,79,80,81]

theorem n225 : ForcedUpper s329 s330 19 :=
  forced_leaf_upper [] [(3,3),(35,23),(55,2),(62,1),(73,3),(74,3)] (by decide)

abbrev s331 := fs [10,47]

abbrev s332 := fs [3,5,6,9,10,16,18,19,24,44,47,55,57,58,59,62,64,73,74,76,77,79,80,81]

theorem n226 : ForcedUpper s331 s332 19 :=
  forced_leaf_upper [[18,76],[62,77],[64,81]] [(3,3),(57,1)] (by decide)

abbrev s333 := fs [10,35,47]

abbrev s334 := fs [3,5,6,9,10,16,18,19,24,35,44,47,55,57,58,62,64,73,74,76,77,79,80,81]

theorem n227 : ForcedUpper s333 s334 19 :=
  forced_leaf_upper [[3,19],[6,64],[18,76],[57,79],[62,77]] [] (by decide)

abbrev s335 := fs [3,5,6,9,10,16,18,19,24,35,44,47,55,57,58,59,62,64,73,74,76,77,79,80,81]

theorem n228 : ForcedUpper s331 s335 19 :=
  branch 35 [(59,35,47)] n226 n227 (by decide)

abbrev s336 := fs [10,47,63]

abbrev s337 := fs [3,5,6,9,10,16,18,19,24,35,44,47,57,58,59,62,63,64,73,74,76,77,80,81]

theorem n229 : ForcedUpper s336 s337 19 :=
  forced_leaf_upper [[18,76],[35,59],[62,77],[64,81]] [(3,3)] (by decide)

abbrev s338 := fs [3,5,6,9,10,16,18,19,24,35,44,47,55,57,58,59,62,63,64,73,74,76,77,79,80,81]

theorem n230 : ForcedUpper s331 s338 19 :=
  branch 63 [(55,47,63),(79,47,63)] n228 n229 (by decide)

theorem n231 : ForcedUpper s329 s338 19 :=
  branch 47 [] n225 n230 (by decide)

abbrev s339 := fs [10,72]

abbrev s340 := fs [3,5,6,9,10,16,18,19,24,35,47,55,57,58,59,62,63,64,72,73,74,77,79,80,81]

theorem n232 : ForcedUpper s339 s340 19 :=
  forced_leaf_upper [[63,81],[64,80],[73,74]] [(3,3),(47,15),(57,1)] (by decide)

abbrev s341 := fs [10,72,76]

abbrev s342 := fs [3,5,6,9,10,16,18,19,24,35,47,55,57,58,59,62,63,64,72,73,76,77,79,81]

theorem n233 : ForcedUpper s341 s342 19 :=
  forced_leaf_upper [[18,47],[63,81],[73,79]] [(3,3),(57,1)] (by decide)

abbrev s343 := fs [3,5,6,9,10,16,18,19,24,35,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n234 : ForcedUpper s339 s343 19 :=
  branch 76 [(74,72,76),(80,72,76)] n232 n233 (by decide)

abbrev s344 := fs [10,44,72]

abbrev s345 := fs [3,5,6,9,10,18,19,24,35,44,47,55,57,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n235 : ForcedUpper s344 s345 19 :=
  forced_leaf_upper [[9,79],[24,64],[59,74],[62,80],[63,81]] [(3,16)] (by decide)

abbrev s346 := fs [3,5,6,9,10,16,18,19,24,35,44,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n236 : ForcedUpper s339 s346 19 :=
  branch 44 [(16,44,72),(58,44,72)] n234 n235 (by decide)

theorem n237 : ForcedUpper s329 s346 19 :=
  branch 72 [] n231 n236 (by decide)

abbrev s347 := fs [10,36]

abbrev s348 := fs [3,5,6,9,10,16,18,19,24,35,36,44,47,57,59,63,64,72,73,74,76,77,79,80,81]

theorem n238 : ForcedUpper s347 s348 19 :=
  forced_leaf_upper [[9,63]] [(3,16),(18,29),(24,20),(72,1),(77,2)] (by decide)

abbrev s349 := fs [10,36,55]

abbrev s350 := fs [3,5,6,9,10,16,18,19,24,35,36,44,47,55,57,59,63,64,72,73,76,77,79,80,81]

theorem n239 : ForcedUpper s349 s350 19 :=
  forced_leaf_upper [[9,63],[57,59],[64,73]] [(3,16),(16,28),(18,29)] (by decide)

end InternalThree.ForcedN81C19


namespace InternalThree.ForcedN81C19

open IndependenceCertificate

abbrev s351 := fs [3,5,6,9,10,16,18,19,24,35,36,44,47,55,57,59,63,64,72,73,74,76,77,79,80,81]

theorem n240 : ForcedUpper s347 s351 19 :=
  branch 55 [(74,36,55)] n238 n239 (by decide)

abbrev s352 := fs [10,36,58]

abbrev s353 := fs [3,5,6,9,10,16,18,19,24,35,36,44,55,57,58,59,63,64,72,73,74,76,77,79,81]

theorem n241 : ForcedUpper s352 s353 19 :=
  forced_leaf_upper [[9,63],[35,81],[44,72],[55,74],[57,59]] [(73,3)] (by decide)

abbrev s354 := fs [3,5,6,9,10,16,18,19,24,35,36,44,47,55,57,58,59,63,64,72,73,74,76,77,79,80,81]

theorem n242 : ForcedUpper s347 s354 19 :=
  branch 58 [(47,36,58),(80,36,58)] n240 n241 (by decide)

abbrev s355 := fs [3,5,6,9,10,16,18,19,24,35,36,44,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n243 : ForcedUpper s329 s355 19 :=
  branch 36 [(62,10,36)] n237 n242 (by decide)

abbrev s356 := fs [1,10]

abbrev s357 := fs [1,3,5,6,9,10,16,18,24,35,36,44,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n244 : ForcedUpper s356 s357 19 :=
  forced_leaf_upper [[3,5],[18,35],[24,47],[36,62]] [(9,35),(55,9),(57,1),(63,9),(74,3)] (by decide)

abbrev s358 := fs [1,3,5,6,9,10,16,18,19,24,35,36,44,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n245 : ForcedUpper s329 s358 19 :=
  branch 1 [(19,1,10)] n243 n244 (by decide)

abbrev s359 := fs [10,42]

abbrev s360 := fs [3,5,6,9,10,16,18,19,24,35,42,44,47,55,57,58,62,63,64,73,76,77,80,81]

theorem n246 : ForcedUpper s359 s360 19 :=
  forced_leaf_upper [[3,81],[6,24]] [(18,29),(44,18),(55,9)] (by decide)

abbrev s361 := fs [10,36,42]

abbrev s362 := fs [3,5,6,9,10,16,18,19,24,35,36,42,44,47,55,57,58,63,64,73,76,77,80,81]

theorem n247 : ForcedUpper s361 s362 19 :=
  forced_leaf_upper [[3,81],[6,24],[9,63],[58,80]] [(55,9)] (by decide)

abbrev s363 := fs [3,5,6,9,10,16,18,19,24,35,36,42,44,47,55,57,58,62,63,64,73,76,77,80,81]

theorem n248 : ForcedUpper s359 s363 19 :=
  branch 36 [(62,10,36)] n246 n247 (by decide)

abbrev s364 := fs [10,42,59]

abbrev s365 := fs [3,5,6,9,10,16,18,19,24,35,36,42,44,47,55,57,58,59,62,63,64,73,77,80,81]

theorem n249 : ForcedUpper s364 s365 19 :=
  forced_leaf_upper [[3,81],[6,24],[35,47],[36,62],[55,63],[57,58]] [] (by decide)

abbrev s366 := fs [3,5,6,9,10,16,18,19,24,35,36,42,44,47,55,57,58,59,62,63,64,73,76,77,80,81]

theorem n250 : ForcedUpper s359 s366 19 :=
  branch 59 [(76,42,59)] n248 n249 (by decide)

abbrev s367 := fs [1,10,42]

abbrev s368 := fs [1,3,5,6,9,10,16,18,24,35,36,42,44,47,55,57,58,59,62,63,64,73,76,77,80,81]

theorem n251 : ForcedUpper s367 s368 19 :=
  forced_leaf_upper [[3,81],[5,9],[6,24],[18,35],[36,62],[59,76]] [(47,8)] (by decide)

abbrev s369 := fs [1,3,5,6,9,10,16,18,19,24,35,36,42,44,47,55,57,58,59,62,63,64,73,76,77,80,81]

theorem n252 : ForcedUpper s359 s369 19 :=
  branch 1 [(19,1,10)] n250 n251 (by decide)

abbrev s370 := fs [10,42,72]

abbrev s371 := fs [1,3,5,6,9,10,16,18,19,24,35,36,42,44,47,55,58,59,62,63,64,72,73,76,77,80,81]

theorem n253 : ForcedUpper s370 s371 19 :=
  forced_leaf_upper [[1,19],[3,81],[6,24],[16,44],[36,62],[59,76],[64,80]] [(47,8)] (by decide)

abbrev s372 := fs [1,3,5,6,9,10,16,18,19,24,35,36,42,44,47,55,57,58,59,62,63,64,72,73,76,77,80,81]

theorem n254 : ForcedUpper s359 s372 19 :=
  branch 72 [(57,42,72)] n252 n253 (by decide)

abbrev s373 := fs [10,42,79]

abbrev s374 := fs [1,3,6,9,10,16,18,19,24,35,36,42,44,47,55,57,58,59,62,63,64,72,73,76,77,79,80,81]

theorem n255 : ForcedUpper s373 s374 19 :=
  forced_leaf_upper [[1,19],[3,81],[6,24],[9,44],[35,57],[36,62],[47,63],[73,76]] [(64,8)] (by decide)

abbrev s375 := fs [1,3,5,6,9,10,16,18,19,24,35,36,42,44,47,55,57,58,59,62,63,64,72,73,76,77,79,80,81]

theorem n256 : ForcedUpper s359 s375 19 :=
  branch 79 [(5,42,79)] n254 n255 (by decide)

abbrev s376 := fs [1,3,5,6,9,10,16,18,19,24,35,36,42,44,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n257 : ForcedUpper s329 s376 19 :=
  branch 42 [(74,10,42)] n245 n256 (by decide)

abbrev s377 := fs [10,15]

abbrev s378 := fs [1,3,6,9,10,15,16,18,19,24,35,42,44,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n258 : ForcedUpper s377 s378 19 :=
  forced_leaf_upper [[1,19],[3,9],[6,24],[35,55],[42,74],[44,73],[47,79]] [(57,1),(62,1),(72,4)] (by decide)

abbrev s379 := fs [10,15,36]

abbrev s380 := fs [1,3,6,9,10,15,16,18,19,24,35,36,42,44,47,55,58,59,63,64,72,73,74,76,77,79,80,81]

theorem n259 : ForcedUpper s379 s380 19 :=
  forced_leaf_upper [[1,19],[3,9],[6,24],[35,55],[42,74],[44,73],[47,79],[58,80]] [(63,9)] (by decide)

abbrev s381 := fs [1,3,6,9,10,15,16,18,19,24,35,36,42,44,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n260 : ForcedUpper s377 s381 19 :=
  branch 36 [(57,15,36),(62,10,36)] n258 n259 (by decide)

abbrev s382 := fs [1,3,5,6,9,10,15,16,18,19,24,35,36,42,44,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n261 : ForcedUpper s329 s382 19 :=
  branch 15 [(5,10,15)] n257 n260 (by decide)

abbrev s383 := fs [10,34]

abbrev s384 := fs [1,3,9,10,15,16,18,19,24,34,35,42,47,57,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n262 : ForcedUpper s383 s384 19 :=
  forced_leaf_upper [[1,19],[9,59],[42,74],[57,80]] [(15,32),(62,1),(73,4)] (by decide)

abbrev s385 := fs [6,10,34]

abbrev s386 := fs [1,3,6,9,10,15,16,18,19,24,34,35,42,47,57,59,63,64,72,73,74,76,77,79,80,81]

theorem n263 : ForcedUpper s385 s386 19 :=
  forced_leaf_upper [[1,19],[9,59],[15,24],[35,64],[42,74],[57,80]] [(18,29)] (by decide)

abbrev s387 := fs [1,3,6,9,10,15,16,18,19,24,34,35,42,47,57,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n264 : ForcedUpper s383 s387 19 :=
  branch 6 [(62,6,34)] n262 n263 (by decide)

abbrev s388 := fs [10,34,55]

abbrev s389 := fs [1,3,6,9,10,15,16,18,19,24,34,35,42,47,55,57,59,62,63,64,72,73,74,77,79,80,81]

theorem n265 : ForcedUpper s388 s389 19 :=
  forced_leaf_upper [[1,19],[6,62],[9,59],[15,35],[42,74],[47,63],[57,80],[64,73]] [] (by decide)

abbrev s390 := fs [1,3,6,9,10,15,16,18,19,24,34,35,42,47,55,57,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n266 : ForcedUpper s383 s390 19 :=
  branch 55 [(76,34,55)] n264 n265 (by decide)

abbrev s391 := fs [10,34,44]

abbrev s392 := fs [1,3,6,9,10,15,16,18,19,34,35,42,44,47,55,57,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n267 : ForcedUpper s391 s392 19 :=
  forced_leaf_upper [[1,19],[6,62],[9,59],[15,73],[16,72],[42,74],[55,76],[57,80]] [(77,2)] (by decide)

abbrev s393 := fs [1,3,6,9,10,15,16,18,19,24,34,35,42,44,47,55,57,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n268 : ForcedUpper s383 s393 19 :=
  branch 44 [(24,34,44)] n266 n267 (by decide)

abbrev s394 := fs [10,34,36]

abbrev s395 := fs [1,3,6,9,10,15,16,18,19,24,34,36,42,44,47,55,57,59,63,64,72,73,74,76,77,79,80,81]

theorem n269 : ForcedUpper s394 s395 19 :=
  forced_leaf_upper [[1,19],[9,59],[15,57],[24,44],[42,74],[55,76]] [(47,16),(64,8),(73,4)] (by decide)

abbrev s396 := fs [1,3,6,9,10,15,16,18,19,24,34,35,36,42,44,47,55,57,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n270 : ForcedUpper s383 s396 19 :=
  branch 36 [(35,34,36),(62,10,36)] n268 n269 (by decide)

abbrev s397 := fs [5,10,34]

abbrev s398 := fs [3,5,6,9,10,16,18,19,24,34,35,36,44,47,55,57,59,62,64,72,73,74,76,77,79,80,81]

theorem n271 : ForcedUpper s397 s398 19 :=
  forced_leaf_upper [[6,62],[9,59],[24,44],[35,36],[55,76],[57,80]] [(47,17),(72,1)] (by decide)

abbrev s399 := fs [5,10,34,42]

abbrev s400 := fs [3,5,6,9,10,16,18,19,24,34,35,36,42,44,47,55,57,59,62,64,72,73,76,77,80,81]

theorem n272 : ForcedUpper s399 s400 19 :=
  forced_leaf_upper [[3,81],[6,62],[9,59],[24,44],[35,36],[55,76],[57,72]] [] (by decide)

abbrev s401 := fs [3,5,6,9,10,16,18,19,24,34,35,36,42,44,47,55,57,59,62,64,72,73,74,76,77,79,80,81]

theorem n273 : ForcedUpper s397 s401 19 :=
  branch 42 [(74,10,42),(79,5,42)] n271 n272 (by decide)

abbrev s402 := fs [1,5,10,34]

abbrev s403 := fs [1,5,6,10,16,18,24,34,35,36,42,44,47,55,57,59,62,64,72,73,74,76,77,79,80,81]

theorem n274 : ForcedUpper s402 s403 19 :=
  forced_leaf_upper [[6,62],[18,35],[24,44],[42,79],[55,76],[57,80]] [(72,1)] (by decide)

abbrev s404 := fs [1,3,5,6,9,10,16,18,19,24,34,35,36,42,44,47,55,57,59,62,64,72,73,74,76,77,79,80,81]

theorem n275 : ForcedUpper s397 s404 19 :=
  branch 1 [(3,1,5),(9,1,5),(19,1,10)] n273 n274 (by decide)

abbrev s405 := fs [1,3,5,6,9,10,15,16,18,19,24,34,35,36,42,44,47,55,57,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n276 : ForcedUpper s383 s405 19 :=
  branch 5 [(15,5,10),(63,5,34)] n270 n275 (by decide)

abbrev s406 := fs [1,3,5,6,9,10,15,16,18,19,24,34,35,36,42,44,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n277 : ForcedUpper s329 s406 19 :=
  branch 34 [(58,10,34)] n261 n276 (by decide)

abbrev s407 := fs [10,45]

abbrev s408 := fs [1,3,5,6,9,10,16,18,19,24,34,36,42,44,45,47,55,57,58,63,64,72,73,76,77,79]

theorem n278 : ForcedUpper s407 s408 19 :=
  forced_leaf_upper [[1,19],[3,24],[18,72],[34,58]] [(5,37),(9,27),(55,9)] (by decide)

abbrev s409 := fs [10,45,59]

abbrev s410 := fs [1,3,5,6,9,10,16,18,19,24,34,36,42,44,45,47,55,57,58,59,63,64,72,76,77,79]

theorem n279 : ForcedUpper s409 s410 19 :=
  forced_leaf_upper [[1,19],[3,24],[9,34],[18,72],[42,76],[55,57]] [(36,11)] (by decide)

end InternalThree.ForcedN81C19


namespace InternalThree.ForcedN81C19

open IndependenceCertificate

abbrev s411 := fs [1,3,5,6,9,10,16,18,19,24,34,36,42,44,45,47,55,57,58,59,63,64,72,73,76,77,79]

theorem n280 : ForcedUpper s407 s411 19 :=
  branch 59 [(73,45,59)] n278 n279 (by decide)

abbrev s412 := fs [10,15,45]

abbrev s413 := fs [1,3,6,9,10,15,16,18,19,24,34,36,42,44,45,47,55,57,58,59,63,64,72,73,76,77,79]

theorem n281 : ForcedUpper s412 s413 19 :=
  forced_leaf_upper [[1,19],[3,9],[6,24],[18,72],[34,58],[36,57],[44,73],[47,79]] [] (by decide)

abbrev s414 := fs [1,3,5,6,9,10,15,16,18,19,24,34,36,42,44,45,47,55,57,58,59,63,64,72,73,76,77,79]

theorem n282 : ForcedUpper s407 s414 19 :=
  branch 15 [(5,10,15)] n280 n281 (by decide)

abbrev s415 := fs [10,35,45]

abbrev s416 := fs [3,5,6,9,10,15,16,18,19,24,35,36,42,44,45,47,57,58,59,63,64,72,73,76,77,79]

theorem n283 : ForcedUpper s415 s416 19 :=
  forced_leaf_upper [[3,19],[5,15],[6,64],[18,72],[57,79],[59,73]] [(36,11)] (by decide)

abbrev s417 := fs [10,34,35,45]

abbrev s418 := fs [3,5,6,9,10,15,16,18,19,24,34,35,42,44,45,47,57,59,63,64,72,73,76,77,79]

theorem n284 : ForcedUpper s417 s418 19 :=
  forced_leaf_upper [[3,19],[5,63],[6,64],[18,72],[57,79],[59,73]] [] (by decide)

abbrev s419 := fs [3,5,6,9,10,15,16,18,19,24,34,35,36,42,44,45,47,57,58,59,63,64,72,73,76,77,79]

theorem n285 : ForcedUpper s415 s419 19 :=
  branch 34 [(36,34,35),(58,10,34)] n283 n284 (by decide)

abbrev s420 := fs [1,10,35,45]

abbrev s421 := fs [1,3,5,6,9,10,15,16,24,34,35,36,42,44,45,47,57,58,59,63,64,72,73,76,77,79]

theorem n286 : ForcedUpper s420 s421 19 :=
  forced_leaf_upper [[3,5],[6,64],[24,47],[34,36],[57,79],[59,73]] [(44,14)] (by decide)

abbrev s422 := fs [1,3,5,6,9,10,15,16,18,19,24,34,35,36,42,44,45,47,57,58,59,63,64,72,73,76,77,79]

theorem n287 : ForcedUpper s415 s422 19 :=
  branch 1 [(18,1,35),(19,1,10)] n285 n286 (by decide)

abbrev s423 := fs [1,3,5,6,9,10,15,16,18,19,24,34,35,36,42,44,45,47,55,57,58,59,63,64,72,73,76,77,79]

theorem n288 : ForcedUpper s407 s423 19 :=
  branch 35 [(55,35,45)] n282 n287 (by decide)

abbrev s424 := fs [10,45,62]

abbrev s425 := fs [1,3,5,6,9,10,15,16,18,19,24,34,35,42,44,45,47,55,57,58,59,62,63,64,72,73,76,77]

theorem n289 : ForcedUpper s424 s425 19 :=
  forced_leaf_upper [[1,19],[3,24],[5,15],[18,72],[34,58],[35,55],[47,77],[59,73],[63,64]] [] (by decide)

abbrev s426 := fs [1,3,5,6,9,10,15,16,18,19,24,34,35,36,42,44,45,47,55,57,58,59,62,63,64,72,73,76,77,79]

theorem n290 : ForcedUpper s407 s426 19 :=
  branch 62 [(36,10,62),(79,45,62)] n288 n289 (by decide)

abbrev s427 := fs [10,45,74]

abbrev s428 := fs [1,3,5,6,9,10,15,18,19,24,34,35,36,44,45,47,55,57,58,59,62,63,64,73,74,76,77,79]

theorem n291 : ForcedUpper s427 s428 19 :=
  forced_leaf_upper [[1,19],[3,24],[5,15],[34,58],[36,55],[59,73],[62,79]] [(6,29),(18,29)] (by decide)

abbrev s429 := fs [10,45,72,74]

abbrev s430 := fs [1,3,5,6,9,10,15,19,24,34,35,36,44,45,47,55,57,58,59,62,63,64,72,74,77,79]

theorem n292 : ForcedUpper s429 s430 19 :=
  forced_leaf_upper [[1,19],[3,24],[5,15],[34,58],[35,55],[44,59],[62,79]] [] (by decide)

abbrev s431 := fs [1,3,5,6,9,10,15,18,19,24,34,35,36,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79]

theorem n293 : ForcedUpper s427 s431 19 :=
  branch 72 [(18,45,72),(73,72,74),(76,72,74)] n291 n292 (by decide)

abbrev s432 := fs [1,3,5,6,9,10,15,16,18,19,24,34,35,36,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79]

theorem n294 : ForcedUpper s407 s432 19 :=
  branch 74 [(16,45,74),(42,10,74)] n290 n293 (by decide)

abbrev s433 := fs [10,45,81]

abbrev s434 := fs [1,3,5,6,10,15,16,18,19,24,34,35,36,42,44,45,47,55,57,58,59,62,64,72,73,74,76,77,79,81]

theorem n295 : ForcedUpper s433 s434 19 :=
  forced_leaf_upper [[1,19],[3,24],[5,15],[16,74],[18,72],[34,58],[35,55],[36,62],[47,64],[73,77]] [(42,17)] (by decide)

abbrev s435 := fs [1,3,5,6,9,10,15,16,18,19,24,34,35,36,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,81]

theorem n296 : ForcedUpper s407 s435 19 :=
  branch 81 [(9,45,81),(63,45,81)] n294 n295 (by decide)

abbrev s436 := fs [1,3,5,6,9,10,15,16,18,19,24,34,35,36,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n297 : ForcedUpper s329 s436 19 :=
  branch 45 [(80,10,45)] n277 n296 (by decide)

abbrev s437 := fs [2,10]

abbrev s438 := fs [2,3,5,9,10,15,16,19,24,34,35,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n298 : ForcedUpper s437 s438 19 :=
  forced_leaf_upper [[5,15],[9,16],[34,58],[42,74],[45,80]] [(3,16),(24,20),(47,15),(55,2),(63,9),(73,3)] (by decide)

abbrev s439 := fs [1,2,10]

abbrev s440 := fs [1,2,5,10,15,16,24,34,35,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n299 : ForcedUpper s439 s440 19 :=
  forced_leaf_upper [[5,15],[24,47],[34,58],[42,74],[45,80]] [(16,28),(35,22),(62,1),(73,4)] (by decide)

abbrev s441 := fs [1,2,9,10]

abbrev s442 := fs [1,2,9,10,15,24,34,35,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n300 : ForcedUpper s441 s442 19 :=
  forced_leaf_upper [[24,47],[34,58],[42,74],[44,79],[45,80]] [(15,20),(62,1),(73,4)] (by decide)

abbrev s443 := fs [1,2,5,9,10,15,16,24,34,35,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n301 : ForcedUpper s439 s443 19 :=
  branch 9 [(5,1,9),(16,2,9)] n299 n300 (by decide)

abbrev s444 := fs [1,2,3,5,9,10,15,16,19,24,34,35,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n302 : ForcedUpper s437 s444 19 :=
  branch 1 [(3,1,2),(19,1,10)] n298 n301 (by decide)

abbrev s445 := fs [2,10,36]

abbrev s446 := fs [1,2,3,5,9,10,15,16,24,34,35,36,42,44,45,47,55,57,58,59,63,64,72,73,74,76,77,79,80,81]

theorem n303 : ForcedUpper s445 s446 19 :=
  forced_leaf_upper [[1,3],[5,15],[9,16],[34,35],[42,74],[45,80],[47,58]] [(24,20),(55,2),(63,9),(73,3)] (by decide)

abbrev s447 := fs [1,2,3,5,9,10,15,16,19,24,34,35,36,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n304 : ForcedUpper s437 s447 19 :=
  branch 36 [(19,2,36),(62,10,36)] n302 n303 (by decide)

abbrev s448 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,35,36,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n305 : ForcedUpper s329 s448 19 :=
  branch 2 [(6,2,10),(18,2,10)] n297 n304 (by decide)

abbrev s449 := fs [8,10]

abbrev s450 := fs [3,5,8,10,15,16,18,19,24,34,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,81]

theorem n306 : ForcedUpper s449 s450 19 :=
  forced_leaf_upper [[5,15],[16,24],[34,58]] [(18,29),(44,15),(45,17),(55,9),(63,9)] (by decide)

abbrev s451 := fs [8,10,35]

abbrev s452 := fs [3,5,8,10,15,16,18,19,24,34,35,44,45,47,55,57,58,59,63,64,72,73,74,76,77,79,81]

theorem n307 : ForcedUpper s451 s452 19 :=
  forced_leaf_upper [[3,19],[5,15],[16,24],[34,58],[45,55],[47,59],[57,79]] [(73,4)] (by decide)

abbrev s453 := fs [3,5,8,10,15,16,18,19,24,34,35,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,81]

theorem n308 : ForcedUpper s449 s453 19 :=
  branch 35 [(62,8,35)] n306 n307 (by decide)

abbrev s454 := fs [2,8,10]

abbrev s455 := fs [2,3,8,10,15,16,19,24,34,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,81]

theorem n309 : ForcedUpper s454 s455 19 :=
  forced_leaf_upper [[16,24],[34,58]] [(15,29),(45,18),(47,15),(55,2),(72,2)] (by decide)

abbrev s456 := fs [2,8,10,35]

abbrev s457 := fs [2,3,8,10,15,16,19,24,34,35,44,45,47,55,57,58,59,63,64,72,73,74,76,77,79,81]

theorem n310 : ForcedUpper s456 s457 19 :=
  forced_leaf_upper [[3,19],[15,55],[16,24],[34,58],[47,59],[57,79]] [(72,2)] (by decide)

abbrev s458 := fs [2,3,8,10,15,16,19,24,34,35,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,81]

theorem n311 : ForcedUpper s454 s458 19 :=
  branch 35 [(62,8,35)] n309 n310 (by decide)

abbrev s459 := fs [2,3,5,8,10,15,16,18,19,24,34,35,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,81]

theorem n312 : ForcedUpper s449 s459 19 :=
  branch 2 [(5,2,8),(18,2,10)] n308 n311 (by decide)

abbrev s460 := fs [1,8,10]

abbrev s461 := fs [1,2,3,5,8,10,16,18,24,34,35,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,81]

theorem n313 : ForcedUpper s460 s461 19 :=
  forced_leaf_upper [[2,3,5],[16,24],[34,58],[35,62]] [(18,27),(44,15),(55,9),(77,2)] (by decide)

abbrev s462 := fs [1,2,3,5,8,10,15,16,18,19,24,34,35,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,81]

theorem n314 : ForcedUpper s449 s462 19 :=
  branch 1 [(15,1,8),(19,1,10)] n312 n313 (by decide)

abbrev s463 := fs [8,10,42]

abbrev s464 := fs [1,2,3,5,8,10,15,16,18,19,24,34,35,42,44,45,47,55,57,58,59,62,63,64,72,73,77,79,81]

theorem n315 : ForcedUpper s463 s464 19 :=
  forced_leaf_upper [[1,19],[2,18],[3,81],[5,15],[16,24],[34,58],[35,62],[57,72]] [(45,14),(47,16)] (by decide)

abbrev s465 := fs [1,2,3,5,8,10,15,16,18,19,24,34,35,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,81]

theorem n316 : ForcedUpper s449 s465 19 :=
  branch 42 [(74,10,42),(76,8,42)] n314 n315 (by decide)

abbrev s466 := fs [8,10,36]

abbrev s467 := fs [1,3,5,8,10,16,18,19,24,34,35,36,44,45,47,55,57,58,59,63,72,73,74,76,77,79,81]

theorem n317 : ForcedUpper s466 s467 19 :=
  forced_leaf_upper [[1,19],[16,24],[34,58],[55,74]] [(18,29),(35,22),(45,14),(63,9)] (by decide)

abbrev s468 := fs [8,10,36,42]

abbrev s469 := fs [1,3,5,8,10,16,18,19,24,34,35,36,42,44,45,47,55,57,58,59,63,72,73,77,79,81]

theorem n318 : ForcedUpper s468 s469 19 :=
  forced_leaf_upper [[1,19],[3,81],[5,79],[16,24],[34,58],[57,72]] [(45,14)] (by decide)

abbrev s470 := fs [1,3,5,8,10,16,18,19,24,34,35,36,42,44,45,47,55,57,58,59,63,72,73,74,76,77,79,81]

theorem n319 : ForcedUpper s466 s470 19 :=
  branch 42 [(74,10,42),(76,8,42)] n317 n318 (by decide)

end InternalThree.ForcedN81C19


namespace InternalThree.ForcedN81C19

open IndependenceCertificate

abbrev s471 := fs [2,8,10,36]

abbrev s472 := fs [1,2,3,8,10,16,24,34,35,36,42,44,45,47,55,57,58,59,63,72,73,74,76,77,79,81]

theorem n320 : ForcedUpper s471 s472 19 :=
  forced_leaf_upper [[1,3],[16,24],[34,35],[42,76],[47,58],[55,74]] [(45,14)] (by decide)

abbrev s473 := fs [1,2,3,5,8,10,16,18,19,24,34,35,36,42,44,45,47,55,57,58,59,63,72,73,74,76,77,79,81]

theorem n321 : ForcedUpper s466 s473 19 :=
  branch 2 [(5,2,8),(18,2,10),(19,2,36)] n319 n320 (by decide)

abbrev s474 := fs [8,10,15,36]

abbrev s475 := fs [2,3,8,10,15,16,18,19,24,34,35,36,42,44,45,47,55,58,59,63,72,73,74,76,77,79,81]

theorem n322 : ForcedUpper s474 s475 19 :=
  forced_leaf_upper [[2,19],[16,24],[34,58],[35,55],[42,76],[44,73],[47,79]] [(18,27)] (by decide)

abbrev s476 := fs [1,2,3,5,8,10,15,16,18,19,24,34,35,36,42,44,45,47,55,57,58,59,63,72,73,74,76,77,79,81]

theorem n323 : ForcedUpper s466 s476 19 :=
  branch 15 [(1,8,15),(5,10,15),(57,15,36)] n321 n322 (by decide)

abbrev s477 := fs [1,2,3,5,8,10,15,16,18,19,24,34,35,36,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,81]

theorem n324 : ForcedUpper s449 s477 19 :=
  branch 36 [(62,10,36),(64,8,36)] n316 n323 (by decide)

abbrev s478 := fs [8,10,80]

abbrev s479 := fs [1,2,3,5,8,10,15,16,18,19,24,34,35,36,42,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n325 : ForcedUpper s478 s479 19 :=
  forced_leaf_upper [[1,19],[2,18],[5,15],[16,24],[34,57],[35,62],[36,58],[42,76],[64,72],[74,77],[79,81]] [(55,4)] (by decide)

abbrev s480 := fs [1,2,3,5,8,10,15,16,18,19,24,34,35,36,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n326 : ForcedUpper s449 s480 19 :=
  branch 80 [(44,8,80),(45,10,80)] n324 n325 (by decide)

abbrev s481 := fs [1,2,3,5,6,8,9,10,15,16,18,19,24,34,35,36,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n327 : ForcedUpper s329 s481 19 :=
  branch 8 [(6,8,10),(9,8,10)] n305 n326 (by decide)

theorem n328 : ForcedUpper ∅ s481 19 :=
  branch 10 [] n224 n327 (by decide)

abbrev s482 := fs [40]

abbrev s483 := fs [1,2,5,6,9,10,15,16,19,24,34,36,40,42,45,47,55,57,59,62,63,72,73,76,77,80,81]

theorem n329 : ForcedUpper s482 s483 19 :=
  forced_leaf_upper [] [(1,9),(2,7),(5,29),(6,18),(15,21),(45,14),(47,15),(72,4)] (by decide)

abbrev s484 := fs [40,64]

abbrev s485 := fs [1,2,5,6,9,10,15,19,24,34,36,40,42,45,47,55,57,59,62,63,64,72,73,76,77,80,81]

theorem n330 : ForcedUpper s484 s485 19 :=
  forced_leaf_upper [[47,81],[55,73],[62,63],[72,80]] [(1,4),(2,17),(6,9),(42,17)] (by decide)

abbrev s486 := fs [1,2,5,6,9,10,15,16,19,24,34,36,40,42,45,47,55,57,59,62,63,64,72,73,76,77,80,81]

theorem n331 : ForcedUpper s482 s486 19 :=
  branch 64 [(16,40,64)] n329 n330 (by decide)

abbrev s487 := fs [40,58]

abbrev s488 := fs [1,2,5,6,9,15,16,19,24,34,40,42,45,47,55,57,58,62,63,64,72,73,77,80,81]

theorem n332 : ForcedUpper s487 s488 19 :=
  forced_leaf_upper [[16,64]] [(1,4),(6,9),(42,15),(47,8),(73,4)] (by decide)

abbrev s489 := fs [40,58,59]

abbrev s490 := fs [1,2,5,6,9,15,16,19,24,34,40,42,45,47,55,58,59,62,63,64,72,73,77,80,81]

theorem n333 : ForcedUpper s489 s490 19 :=
  forced_leaf_upper [[9,34],[16,64],[45,73],[55,63]] [(6,9),(47,15)] (by decide)

abbrev s491 := fs [1,2,5,6,9,15,16,19,24,34,40,42,45,47,55,57,58,59,62,63,64,72,73,77,80,81]

theorem n334 : ForcedUpper s487 s491 19 :=
  branch 59 [(57,58,59)] n332 n333 (by decide)

abbrev s492 := fs [10,40,58]

abbrev s493 := fs [1,2,5,6,9,10,15,16,19,24,40,42,45,47,55,57,58,59,62,63,64,72,73,77,80,81]

theorem n335 : ForcedUpper s492 s493 19 :=
  forced_leaf_upper [[1,19],[2,6],[5,15],[16,64],[45,80],[57,59]] [(73,4)] (by decide)

abbrev s494 := fs [1,2,5,6,9,10,15,16,19,24,34,40,42,45,47,55,57,58,59,62,63,64,72,73,77,80,81]

theorem n336 : ForcedUpper s487 s494 19 :=
  branch 10 [(34,10,58)] n334 n335 (by decide)

abbrev s495 := fs [36,40,58]

abbrev s496 := fs [1,2,5,6,9,10,15,16,19,24,34,36,40,42,45,55,57,58,59,62,63,64,72,73,77,81]

theorem n337 : ForcedUpper s495 s496 19 :=
  forced_leaf_upper [[2,19],[9,63],[10,62],[15,57],[16,64]] [(6,18),(73,4)] (by decide)

abbrev s497 := fs [1,2,5,6,9,10,15,16,19,24,34,36,40,42,45,47,55,57,58,59,62,63,64,72,73,77,80,81]

theorem n338 : ForcedUpper s487 s497 19 :=
  branch 36 [(47,36,58),(80,36,58)] n336 n337 (by decide)

abbrev s498 := fs [1,2,5,6,9,10,15,16,19,24,34,36,40,42,45,47,55,57,58,59,62,63,64,72,73,76,77,80,81]

theorem n339 : ForcedUpper s482 s498 19 :=
  branch 58 [(76,40,58)] n331 n338 (by decide)

abbrev s499 := fs [18,40]

abbrev s500 := fs [1,5,6,9,10,15,16,18,19,24,34,36,40,42,45,47,55,57,58,59,63,64,72,73,76,77,80,81]

theorem n340 : ForcedUpper s499 s500 19 :=
  forced_leaf_upper [[16,64],[45,72],[47,76]] [(1,9),(5,29),(6,18),(36,22),(55,2),(73,4)] (by decide)

abbrev s501 := fs [2,18,40]

abbrev s502 := fs [1,2,5,6,9,15,16,18,19,24,36,40,42,45,47,55,57,58,59,63,64,72,73,77,80,81]

theorem n341 : ForcedUpper s501 s502 19 :=
  forced_leaf_upper [[9,16],[19,36],[45,72]] [(6,9),(47,8),(57,1),(73,4)] (by decide)

abbrev s503 := fs [2,18,40,76]

abbrev s504 := fs [1,2,5,6,9,15,16,18,19,24,36,40,42,45,55,57,59,63,64,72,73,76,77,80,81]

theorem n342 : ForcedUpper s503 s504 19 :=
  forced_leaf_upper [[16,64],[19,36],[42,59],[72,80]] [(1,4),(6,9)] (by decide)

abbrev s505 := fs [1,2,5,6,9,15,16,18,19,24,36,40,42,45,47,55,57,58,59,63,64,72,73,76,77,80,81]

theorem n343 : ForcedUpper s501 s505 19 :=
  branch 76 [(47,18,76),(58,40,76)] n341 n342 (by decide)

abbrev s506 := fs [1,2,5,6,9,10,15,16,18,19,24,34,36,40,42,45,47,55,57,58,59,63,64,72,73,76,77,80,81]

theorem n344 : ForcedUpper s499 s506 19 :=
  branch 2 [(10,2,18),(34,2,18)] n340 n343 (by decide)

abbrev s507 := fs [1,2,5,6,9,10,15,16,18,19,24,34,36,40,42,45,47,55,57,58,59,62,63,64,72,73,76,77,80,81]

theorem n345 : ForcedUpper s482 s507 19 :=
  branch 18 [(62,18,40)] n339 n344 (by decide)

abbrev s508 := fs [3,40]

abbrev s509 := fs [2,3,5,6,10,15,16,18,19,24,34,36,40,42,45,47,55,57,58,59,62,63,64,72,73,76,80,81]

theorem n346 : ForcedUpper s508 s509 19 :=
  forced_leaf_upper [[16,64],[18,62],[24,45],[42,81],[58,76]] [(2,17),(5,5),(34,23),(47,8)] (by decide)

abbrev s510 := fs [1,3,40]

abbrev s511 := fs [1,3,6,10,15,16,18,19,24,34,36,40,42,45,47,55,57,58,59,62,63,64,72,73,76,80,81]

theorem n347 : ForcedUpper s510 s511 19 :=
  forced_leaf_upper [[10,19],[16,64],[18,62],[24,45],[42,81],[58,76]] [(15,21),(47,8)] (by decide)

abbrev s512 := fs [1,2,3,5,6,10,15,16,18,19,24,34,36,40,42,45,47,55,57,58,59,62,63,64,72,73,76,80,81]

theorem n348 : ForcedUpper s508 s512 19 :=
  branch 1 [(2,1,3),(5,1,3)] n346 n347 (by decide)

abbrev s513 := fs [3,9,40]

abbrev s514 := fs [2,3,5,9,10,16,18,19,24,34,36,40,42,47,55,57,58,59,62,63,64,72,73,76,80,81]

theorem n349 : ForcedUpper s513 s514 19 :=
  forced_leaf_upper [[2,16],[18,62],[34,59],[36,63],[42,81],[58,76]] [(64,8)] (by decide)

abbrev s515 := fs [1,3,9,40]

abbrev s516 := fs [1,3,9,10,16,18,19,24,34,36,40,42,47,55,57,58,59,62,63,64,72,73,76,80,81]

theorem n350 : ForcedUpper s515 s516 19 :=
  forced_leaf_upper [[10,19],[16,64],[18,62],[24,47],[34,59],[42,81]] [] (by decide)

abbrev s517 := fs [1,2,3,5,9,10,16,18,19,24,34,36,40,42,47,55,57,58,59,62,63,64,72,73,76,80,81]

theorem n351 : ForcedUpper s513 s517 19 :=
  branch 1 [(2,1,3),(5,1,3)] n349 n350 (by decide)

abbrev s518 := fs [3,9,40,45]

abbrev s519 := fs [1,2,3,5,9,10,16,18,19,34,36,40,42,45,47,55,57,58,59,62,63,64,72,73,76,80]

theorem n352 : ForcedUpper s518 s519 19 :=
  forced_leaf_upper [[1,5],[10,80],[16,64],[18,62],[36,63],[58,76],[59,73]] [] (by decide)

abbrev s520 := fs [1,2,3,5,9,10,16,18,19,24,34,36,40,42,45,47,55,57,58,59,62,63,64,72,73,76,80,81]

theorem n353 : ForcedUpper s513 s520 19 :=
  branch 45 [(24,3,45),(81,9,45)] n351 n352 (by decide)

abbrev s521 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,36,40,42,45,47,55,57,58,59,62,63,64,72,73,76,80,81]

theorem n354 : ForcedUpper s508 s521 19 :=
  branch 9 [(6,3,9),(15,3,9)] n348 n353 (by decide)

abbrev s522 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,36,40,42,45,47,55,57,58,59,62,63,64,72,73,76,77,80,81]

theorem n355 : ForcedUpper s482 s522 19 :=
  branch 3 [(77,3,40)] n345 n354 (by decide)

abbrev s523 := fs [40,79]

abbrev s524 := fs [2,3,5,6,9,10,15,16,18,19,24,34,36,40,42,45,55,57,58,59,63,64,72,73,76,77,79,80]

theorem n356 : ForcedUpper s523 s524 19 :=
  forced_leaf_upper [[3,77],[5,42],[16,64],[73,76]] [(2,17),(6,9),(18,27),(34,23),(55,4)] (by decide)

abbrev s525 := fs [40,62,79]

abbrev s526 := fs [2,3,5,6,9,10,15,16,19,24,34,36,40,42,55,57,58,59,62,63,64,72,73,76,77,79,80]

theorem n357 : ForcedUpper s525 s526 19 :=
  forced_leaf_upper [[3,77],[5,42],[6,34],[10,36],[58,76],[63,64]] [(2,7),(55,2)] (by decide)

abbrev s527 := fs [2,3,5,6,9,10,15,16,18,19,24,34,36,40,42,45,55,57,58,59,62,63,64,72,73,76,77,79,80]

theorem n358 : ForcedUpper s523 s527 19 :=
  branch 62 [(18,40,62),(45,62,79)] n356 n357 (by decide)

abbrev s528 := fs [40,47,79]

abbrev s529 := fs [2,3,5,6,9,10,16,18,19,24,34,36,40,42,45,47,55,57,58,59,62,64,72,73,77,79,80]

theorem n359 : ForcedUpper s528 s529 19 :=
  forced_leaf_upper [[3,77],[5,42],[16,64],[18,62],[36,58]] [(2,4),(34,23),(45,14)] (by decide)

end InternalThree.ForcedN81C19


namespace InternalThree.ForcedN81C19

open IndependenceCertificate

abbrev s530 := fs [40,47,76,79]

abbrev s531 := fs [2,3,5,6,9,10,16,19,24,34,36,40,42,45,47,55,57,59,62,64,72,76,77,79,80]

theorem n360 : ForcedUpper s530 s531 19 :=
  forced_leaf_upper [[3,77],[5,42],[16,64],[34,55],[45,62],[72,80]] [] (by decide)

abbrev s532 := fs [2,3,5,6,9,10,16,18,19,24,34,36,40,42,45,47,55,57,58,59,62,64,72,73,76,77,79,80]

theorem n361 : ForcedUpper s528 s532 19 :=
  branch 76 [(18,47,76),(58,40,76),(73,76,79)] n359 n360 (by decide)

abbrev s533 := fs [2,3,5,6,9,10,15,16,18,19,24,34,36,40,42,45,47,55,57,58,59,62,63,64,72,73,76,77,79,80]

theorem n362 : ForcedUpper s523 s533 19 :=
  branch 47 [(15,47,79),(63,47,79)] n358 n361 (by decide)

abbrev s534 := fs [40,79,81]

abbrev s535 := fs [2,3,5,6,9,10,15,16,18,19,24,34,36,40,42,45,47,55,57,58,59,62,63,64,72,73,76,79,81]

theorem n363 : ForcedUpper s534 s535 19 :=
  forced_leaf_upper [[5,42],[9,45],[15,47],[16,64],[18,62],[63,72],[73,76]] [(2,17),(10,24),(55,2)] (by decide)

abbrev s536 := fs [2,3,5,6,9,10,15,16,18,19,24,34,36,40,42,45,47,55,57,58,59,62,63,64,72,73,76,77,79,80,81]

theorem n364 : ForcedUpper s523 s536 19 :=
  branch 81 [(77,79,81),(80,79,81)] n362 n363 (by decide)

abbrev s537 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,36,40,42,45,47,55,57,58,59,62,63,64,72,73,76,77,79,80,81]

theorem n365 : ForcedUpper s482 s537 19 :=
  branch 79 [(1,40,79)] n355 n364 (by decide)

abbrev s538 := fs [35,40]

abbrev s539 := fs [1,2,5,6,9,10,15,16,19,24,34,35,36,40,42,47,55,57,59,62,63,72,73,76,77,80,81]

theorem n366 : ForcedUpper s538 s539 19 :=
  forced_leaf_upper [[15,55],[34,36],[47,59]] [(1,9),(2,7),(6,18),(72,4),(73,4)] (by decide)

abbrev s540 := fs [18,35,40]

abbrev s541 := fs [2,5,6,9,10,15,16,18,19,24,34,35,36,40,42,47,55,57,59,63,72,73,76,77,80,81]

theorem n367 : ForcedUpper s540 s541 19 :=
  forced_leaf_upper [[2,34],[15,55],[47,59]] [(6,18),(9,27),(72,4),(73,4)] (by decide)

abbrev s542 := fs [1,2,5,6,9,10,15,16,18,19,24,34,35,36,40,42,47,55,57,59,62,63,72,73,76,77,80,81]

theorem n368 : ForcedUpper s538 s542 19 :=
  branch 18 [(1,18,35),(62,18,40)] n366 n367 (by decide)

abbrev s543 := fs [35,40,64]

abbrev s544 := fs [1,2,5,9,10,15,18,19,24,34,35,36,40,42,47,55,57,59,62,63,64,72,73,76,77,80,81]

theorem n369 : ForcedUpper s543 s544 19 :=
  forced_leaf_upper [[1,18],[34,36],[47,81],[55,73],[62,63],[72,80]] [(5,5),(42,17)] (by decide)

abbrev s545 := fs [1,2,5,6,9,10,15,16,18,19,24,34,35,36,40,42,47,55,57,59,62,63,64,72,73,76,77,80,81]

theorem n370 : ForcedUpper s538 s545 19 :=
  branch 64 [(6,35,64),(16,40,64)] n368 n369 (by decide)

abbrev s546 := fs [35,40,58]

abbrev s547 := fs [1,2,5,6,9,10,15,16,18,19,24,34,35,40,42,47,55,57,58,62,63,64,72,73,77,80]

theorem n371 : ForcedUpper s546 s547 19 :=
  forced_leaf_upper [[1,18],[6,64],[10,34],[15,55]] [(2,7),(42,15),(47,15)] (by decide)

abbrev s548 := fs [35,40,58,59]

abbrev s549 := fs [1,2,5,6,9,10,15,16,18,19,24,35,40,42,55,58,59,62,63,64,72,73,77,80]

theorem n372 : ForcedUpper s548 s549 19 :=
  forced_leaf_upper [[16,64],[18,62],[55,63]] [(1,4),(6,18)] (by decide)

abbrev s550 := fs [34,35,40,58,59]

abbrev s551 := fs [1,2,5,6,15,16,18,19,24,34,35,40,42,55,58,59,62,63,64,72,73,77,80]

theorem n373 : ForcedUpper s550 s551 19 :=
  forced_leaf_upper [[1,18],[5,63],[15,55],[16,64]] [] (by decide)

abbrev s552 := fs [1,2,5,6,9,10,15,16,18,19,24,34,35,40,42,55,58,59,62,63,64,72,73,77,80]

theorem n374 : ForcedUpper s548 s552 19 :=
  branch 34 [(9,34,59),(10,34,58)] n372 n373 (by decide)

abbrev s553 := fs [1,2,5,6,9,10,15,16,18,19,24,34,35,40,42,47,55,57,58,59,62,63,64,72,73,77,80]

theorem n375 : ForcedUpper s546 s553 19 :=
  branch 59 [(47,35,59),(57,58,59)] n371 n374 (by decide)

abbrev s554 := fs [35,36,40,58]

abbrev s555 := fs [1,2,5,6,9,10,15,16,18,19,24,35,36,40,42,55,57,58,59,62,63,64,72,73,77]

theorem n376 : ForcedUpper s554 s555 19 :=
  forced_leaf_upper [[1,18],[2,19],[9,63],[15,55],[16,64],[57,59]] [] (by decide)

abbrev s556 := fs [1,2,5,6,9,10,15,16,18,19,24,34,35,36,40,42,47,55,57,58,59,62,63,64,72,73,77,80]

theorem n377 : ForcedUpper s546 s556 19 :=
  branch 36 [(34,35,36),(47,36,58),(80,36,58)] n375 n376 (by decide)

abbrev s557 := fs [1,2,5,6,9,10,15,16,18,19,24,34,35,36,40,42,47,55,57,58,59,62,63,64,72,73,76,77,80,81]

theorem n378 : ForcedUpper s538 s557 19 :=
  branch 58 [(76,40,58),(81,35,58)] n370 n377 (by decide)

abbrev s558 := fs [3,35,40]

abbrev s559 := fs [2,3,5,9,10,15,16,18,24,34,35,36,40,42,47,55,57,59,62,63,64,72,73,76,80,81]

theorem n379 : ForcedUpper s558 s559 19 :=
  forced_leaf_upper [[9,15],[16,64],[18,62],[34,36],[42,81],[47,59]] [(72,4)] (by decide)

abbrev s560 := fs [3,35,40,58]

abbrev s561 := fs [2,3,5,9,10,15,16,18,24,34,35,36,40,42,47,55,57,58,59,62,63,64,72,73,80]

theorem n380 : ForcedUpper s560 s561 19 :=
  forced_leaf_upper [[9,15],[10,34],[16,64],[18,62],[36,80],[47,59]] [] (by decide)

abbrev s562 := fs [2,3,5,9,10,15,16,18,24,34,35,36,40,42,47,55,57,58,59,62,63,64,72,73,76,80,81]

theorem n381 : ForcedUpper s558 s562 19 :=
  branch 58 [(76,40,58),(81,35,58)] n379 n380 (by decide)

abbrev s563 := fs [3,6,35,40]

abbrev s564 := fs [2,3,5,6,10,15,16,18,24,34,35,36,40,42,47,55,57,58,59,62,63,72,73,76,80,81]

theorem n382 : ForcedUpper s563 s564 19 :=
  forced_leaf_upper [[2,10],[15,24],[18,62],[34,36],[42,81],[47,59],[58,76]] [] (by decide)

abbrev s565 := fs [2,3,5,6,9,10,15,16,18,24,34,35,36,40,42,47,55,57,58,59,62,63,64,72,73,76,80,81]

theorem n383 : ForcedUpper s558 s565 19 :=
  branch 6 [(9,3,6),(64,6,35)] n381 n382 (by decide)

abbrev s566 := fs [1,3,35,40]

abbrev s567 := fs [1,3,6,9,10,15,16,24,34,35,36,40,42,47,55,57,58,59,62,63,64,72,73,76,80,81]

theorem n384 : ForcedUpper s566 s567 19 :=
  forced_leaf_upper [[9,15],[16,64],[24,47],[34,36],[42,81],[58,76]] [(55,2)] (by decide)

abbrev s568 := fs [1,2,3,5,6,9,10,15,16,18,24,34,35,36,40,42,47,55,57,58,59,62,63,64,72,73,76,80,81]

theorem n385 : ForcedUpper s558 s568 19 :=
  branch 1 [(2,1,3),(5,1,3),(18,1,35)] n383 n384 (by decide)

abbrev s569 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,35,36,40,42,47,55,57,58,59,62,63,64,72,73,76,77,80,81]

theorem n386 : ForcedUpper s538 s569 19 :=
  branch 3 [(19,3,35),(77,3,40)] n378 n385 (by decide)

abbrev s570 := fs [35,40,79]

abbrev s571 := fs [2,5,6,9,10,15,16,18,19,24,35,36,40,42,55,58,59,62,63,72,73,77,79,80]

theorem n387 : ForcedUpper s570 s571 19 :=
  forced_leaf_upper [[5,42],[15,55],[18,62]] [(2,4),(36,22)] (by decide)

abbrev s572 := fs [34,35,40,79]

abbrev s573 := fs [2,5,6,9,10,15,16,18,19,24,34,35,40,42,55,58,59,62,63,72,73,77,79,80]

theorem n388 : ForcedUpper s572 s573 19 :=
  forced_leaf_upper [[5,42],[6,62],[9,59],[10,58],[15,55]] [] (by decide)

abbrev s574 := fs [2,5,6,9,10,15,16,18,19,24,34,35,36,40,42,55,58,59,62,63,72,73,77,79,80]

theorem n389 : ForcedUpper s570 s574 19 :=
  branch 34 [(36,34,35)] n387 n388 (by decide)

abbrev s575 := fs [3,35,40,79]

abbrev s576 := fs [2,3,5,6,9,10,15,16,18,24,34,35,36,40,42,55,58,59,62,63,72,73,79,80]

theorem n390 : ForcedUpper s575 s576 19 :=
  forced_leaf_upper [[5,42],[6,9],[15,55],[18,62],[34,36]] [] (by decide)

abbrev s577 := fs [2,3,5,6,9,10,15,16,18,19,24,34,35,36,40,42,55,58,59,62,63,72,73,77,79,80]

theorem n391 : ForcedUpper s570 s577 19 :=
  branch 3 [(19,3,35),(77,3,40)] n389 n390 (by decide)

abbrev s578 := fs [35,40,76,79]

abbrev s579 := fs [2,3,5,6,9,10,15,16,18,19,24,34,35,36,40,42,55,59,62,63,72,76,77,79,80]

theorem n392 : ForcedUpper s578 s579 19 :=
  forced_leaf_upper [[3,77],[5,42],[15,55],[18,62],[34,36],[72,80]] [] (by decide)

abbrev s580 := fs [2,3,5,6,9,10,15,16,18,19,24,34,35,36,40,42,55,58,59,62,63,72,73,76,77,79,80]

theorem n393 : ForcedUpper s570 s580 19 :=
  branch 76 [(58,40,76),(73,76,79)] n391 n392 (by decide)

abbrev s581 := fs [35,40,64,79]

abbrev s582 := fs [2,3,5,9,10,15,18,19,24,34,35,36,40,42,55,58,59,62,63,64,72,73,76,77,79,80]

theorem n394 : ForcedUpper s581 s582 19 :=
  forced_leaf_upper [[3,77],[5,42],[15,55],[18,62],[34,36],[58,76],[72,80]] [] (by decide)

abbrev s583 := fs [2,3,5,6,9,10,15,16,18,19,24,34,35,36,40,42,55,58,59,62,63,64,72,73,76,77,79,80]

theorem n395 : ForcedUpper s570 s583 19 :=
  branch 64 [(6,35,64),(16,40,64)] n393 n394 (by decide)

abbrev s584 := fs [35,40,79,81]

abbrev s585 := fs [2,3,5,6,9,10,15,16,18,19,24,34,35,36,40,42,55,59,62,63,64,72,73,76,79,81]

theorem n396 : ForcedUpper s584 s585 19 :=
  forced_leaf_upper [[3,19],[5,42],[15,55],[16,64],[18,62],[63,72],[73,76]] [] (by decide)

abbrev s586 := fs [2,3,5,6,9,10,15,16,18,19,24,34,35,36,40,42,55,58,59,62,63,64,72,73,76,77,79,80,81]

theorem n397 : ForcedUpper s570 s586 19 :=
  branch 81 [(58,35,81),(77,79,81),(80,79,81)] n395 n396 (by decide)

abbrev s587 := fs [35,40,47,79]

abbrev s588 := fs [2,3,5,6,9,10,16,18,19,24,34,35,36,40,42,47,55,58,62,64,72,73,76,77,79,80,81]

theorem n398 : ForcedUpper s587 s588 19 :=
  forced_leaf_upper [[3,19],[5,42],[16,64],[18,62],[34,36],[73,76],[80,81]] [(2,4)] (by decide)

abbrev s589 := fs [2,3,5,6,9,10,15,16,18,19,24,34,35,36,40,42,47,55,58,59,62,63,64,72,73,76,77,79,80,81]

theorem n399 : ForcedUpper s570 s589 19 :=
  branch 47 [(15,47,79),(59,35,47),(63,47,79)] n397 n398 (by decide)

end InternalThree.ForcedN81C19


namespace InternalThree.ForcedN81C19

open IndependenceCertificate

abbrev s590 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,35,36,40,42,47,55,57,58,59,62,63,64,72,73,76,77,79,80,81]

theorem n400 : ForcedUpper s538 s590 19 :=
  branch 79 [(1,40,79),(57,35,79)] n386 n399 (by decide)

abbrev s591 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,35,36,40,42,45,47,55,57,58,59,62,63,64,72,73,76,77,79,80,81]

theorem n401 : ForcedUpper s482 s591 19 :=
  branch 35 [(45,35,40)] n365 n400 (by decide)

abbrev s592 := fs [40,74]

abbrev s593 := fs [2,3,5,9,10,15,16,18,19,24,34,35,36,40,47,55,58,59,62,63,64,72,73,74,79,80,81]

theorem n402 : ForcedUpper s592 s593 19 :=
  forced_leaf_upper [[16,64],[18,62],[36,55],[72,73]] [(3,16),(5,5),(9,25),(79,1)] (by decide)

abbrev s594 := fs [1,40,74]

abbrev s595 := fs [1,2,3,5,9,10,15,16,18,19,24,34,35,36,40,47,55,58,59,62,63,64,72,73,74,80,81]

theorem n403 : ForcedUpper s594 s595 19 :=
  forced_leaf_upper [[2,3],[5,9],[10,19],[16,64],[18,62],[24,47],[36,55],[72,73]] [] (by decide)

abbrev s596 := fs [1,2,3,5,9,10,15,16,18,19,24,34,35,36,40,47,55,58,59,62,63,64,72,73,74,79,80,81]

theorem n404 : ForcedUpper s592 s596 19 :=
  branch 1 [(79,1,40)] n402 n403 (by decide)

abbrev s597 := fs [40,42,74]

abbrev s598 := fs [1,2,3,5,9,15,16,18,19,24,34,35,36,40,42,47,55,59,62,63,64,72,73,74,79,80,81]

theorem n405 : ForcedUpper s597 s598 19 :=
  forced_leaf_upper [[3,81],[5,79],[16,64],[18,62],[36,55],[72,73]] [(1,23),(9,25)] (by decide)

abbrev s599 := fs [1,2,3,5,9,10,15,16,18,19,24,34,35,36,40,42,47,55,58,59,62,63,64,72,73,74,79,80,81]

theorem n406 : ForcedUpper s592 s599 19 :=
  branch 42 [(10,42,74),(58,42,74)] n404 n405 (by decide)

abbrev s600 := fs [40,74,77]

abbrev s601 := fs [1,2,5,9,10,15,16,18,19,24,34,35,36,40,42,47,55,58,59,62,63,64,72,73,74,77,81]

theorem n407 : ForcedUpper s600 s601 19 :=
  forced_leaf_upper [[16,64],[18,62],[36,55],[42,58],[72,73]] [(1,9),(5,29),(35,12)] (by decide)

abbrev s602 := fs [40,74,77,79]

abbrev s603 := fs [2,5,9,10,15,16,18,19,24,34,35,36,40,42,47,55,58,59,62,63,64,72,73,74,77,79]

theorem n408 : ForcedUpper s602 s603 19 :=
  forced_leaf_upper [[5,42],[15,47],[16,64],[18,62],[36,55],[72,73]] [(10,24)] (by decide)

abbrev s604 := fs [1,2,5,9,10,15,16,18,19,24,34,35,36,40,42,47,55,58,59,62,63,64,72,73,74,77,79,81]

theorem n409 : ForcedUpper s600 s604 19 :=
  branch 79 [(1,40,79),(81,77,79)] n407 n408 (by decide)

abbrev s605 := fs [1,2,3,5,9,10,15,16,18,19,24,34,35,36,40,42,47,55,58,59,62,63,64,72,73,74,77,79,80,81]

theorem n410 : ForcedUpper s592 s605 19 :=
  branch 77 [(3,40,77),(80,74,77)] n406 n409 (by decide)

abbrev s606 := fs [40,74,76]

abbrev s607 := fs [1,2,3,5,9,10,15,16,18,19,24,34,35,36,40,42,47,55,59,62,63,64,73,74,76,77,79,80,81]

theorem n411 : ForcedUpper s606 s607 19 :=
  forced_leaf_upper [[16,64],[18,62],[34,55],[42,59],[73,79],[77,80]] [(1,23),(3,16),(5,5),(9,27)] (by decide)

abbrev s608 := fs [1,2,3,5,9,10,15,16,18,19,24,34,35,36,40,42,47,55,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n412 : ForcedUpper s592 s608 19 :=
  branch 76 [(58,40,76),(72,74,76)] n410 n411 (by decide)

abbrev s609 := fs [40,45,74]

abbrev s610 := fs [1,2,3,5,9,10,15,18,19,24,34,36,40,42,45,47,55,58,59,62,63,64,73,74,76,77,79,80,81]

theorem n413 : ForcedUpper s609 s610 19 :=
  forced_leaf_upper [[1,79],[3,24],[9,81],[10,42],[18,62],[36,55],[58,76],[59,73],[77,80]] [(5,29)] (by decide)

abbrev s611 := fs [40,45,72,74]

abbrev s612 := fs [1,2,3,5,9,10,15,19,24,34,36,40,42,45,47,55,58,59,62,63,64,72,74,77,79,80,81]

theorem n414 : ForcedUpper s611 s612 19 :=
  forced_leaf_upper [[3,24],[9,81],[36,55],[42,58],[62,79],[64,80]] [(1,9),(5,29)] (by decide)

abbrev s613 := fs [1,2,3,5,9,10,15,18,19,24,34,36,40,42,45,47,55,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n415 : ForcedUpper s609 s613 19 :=
  branch 72 [(18,45,72),(73,72,74),(76,72,74)] n413 n414 (by decide)

abbrev s614 := fs [1,2,3,5,9,10,15,16,18,19,24,34,35,36,40,42,45,47,55,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n416 : ForcedUpper s592 s614 19 :=
  branch 45 [(16,45,74),(35,40,45)] n412 n415 (by decide)

abbrev s615 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,35,36,40,42,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n417 : ForcedUpper s482 s615 19 :=
  branch 74 [(6,40,74),(57,40,74)] n401 n416 (by decide)

abbrev s616 := fs [40,44]

abbrev s617 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,35,40,44,45,47,55,57,59,62,63,72,73,76,77,80,81]

theorem n418 : ForcedUpper s616 s617 19 :=
  forced_leaf_upper [[3,77],[15,73],[16,72],[24,34],[35,45],[62,80]] [(1,4),(2,4),(18,29),(55,2)] (by decide)

abbrev s618 := fs [40,44,58]

abbrev s619 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,35,40,44,45,47,55,57,58,59,62,63,73,77,80,81]

theorem n419 : ForcedUpper s618 s619 19 :=
  forced_leaf_upper [[3,77],[15,73],[24,34],[35,81],[57,59],[62,80]] [(1,4),(2,4),(47,8)] (by decide)

abbrev s620 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,35,40,44,45,47,55,57,58,59,62,63,72,73,76,77,80,81]

theorem n420 : ForcedUpper s616 s620 19 :=
  branch 58 [(72,44,58),(76,40,58)] n418 n419 (by decide)

abbrev s621 := fs [40,44,64]

abbrev s622 := fs [1,2,3,5,6,9,10,15,18,19,34,35,40,44,45,47,55,57,58,59,62,63,64,72,73,76,77,80,81]

theorem n421 : ForcedUpper s621 s622 19 :=
  forced_leaf_upper [[3,77],[6,35],[15,73],[18,62],[47,81],[58,76],[72,80]] [(1,9),(5,29),(55,2)] (by decide)

abbrev s623 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,35,40,44,45,47,55,57,58,59,62,63,64,72,73,76,77,80,81]

theorem n422 : ForcedUpper s616 s623 19 :=
  branch 64 [(16,40,64),(24,44,64)] n420 n421 (by decide)

abbrev s624 := fs [40,44,79]

abbrev s625 := fs [2,3,5,6,10,15,16,18,19,24,34,35,40,44,45,47,55,57,58,59,63,64,72,73,76,77,79,80,81]

theorem n423 : ForcedUpper s624 s625 19 :=
  forced_leaf_upper [[3,77],[15,73],[16,64],[24,34],[35,57],[47,63],[58,76],[80,81]] [(2,4),(18,27)] (by decide)

abbrev s626 := fs [40,44,62,79]

abbrev s627 := fs [2,3,5,6,10,15,16,19,24,34,35,40,44,47,55,57,58,59,62,63,64,72,73,76,77,79,81]

theorem n424 : ForcedUpper s626 s627 19 :=
  forced_leaf_upper [[3,77],[6,34],[15,47],[16,72],[24,64],[35,57],[73,76]] [(55,4)] (by decide)

abbrev s628 := fs [2,3,5,6,10,15,16,18,19,24,34,35,40,44,45,47,55,57,58,59,62,63,64,72,73,76,77,79,80,81]

theorem n425 : ForcedUpper s624 s628 19 :=
  branch 62 [(18,40,62),(45,62,79),(80,44,62)] n423 n424 (by decide)

abbrev s629 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,35,40,44,45,47,55,57,58,59,62,63,64,72,73,76,77,79,80,81]

theorem n426 : ForcedUpper s616 s629 19 :=
  branch 79 [(1,40,79),(9,44,79)] n422 n425 (by decide)

abbrev s630 := fs [40,44,74]

abbrev s631 := fs [1,2,3,5,9,10,15,16,18,19,24,34,35,40,44,45,47,55,58,62,63,64,72,73,74,76,77,79,80,81]

theorem n427 : ForcedUpper s630 s631 19 :=
  forced_leaf_upper [[3,77],[9,79],[15,73],[16,64],[18,62],[24,34],[35,45],[58,72,76]] [(1,9),(47,8)] (by decide)

abbrev s632 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,35,40,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n428 : ForcedUpper s616 s632 19 :=
  branch 74 [(6,40,74),(57,40,74),(59,44,74)] n426 n427 (by decide)

abbrev s633 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,35,36,40,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n429 : ForcedUpper s482 s633 19 :=
  branch 44 [(36,40,44),(42,40,44)] n417 n428 (by decide)

abbrev s634 := fs [8,40]

abbrev s635 := fs [3,5,6,8,9,15,16,18,19,34,36,40,42,45,47,55,57,58,59,62,63,73,77,79,80,81]

theorem n430 : ForcedUpper s634 s635 19 :=
  forced_leaf_upper [[3,77],[18,62]] [(5,37),(9,36),(34,23),(36,11),(55,4)] (by decide)

abbrev s636 := fs [2,8,40]

abbrev s637 := fs [2,3,6,8,9,15,16,18,19,34,36,40,42,45,47,55,57,58,59,62,63,73,77,79,80,81]

theorem n431 : ForcedUpper s636 s637 19 :=
  forced_leaf_upper [[3,77],[9,16],[18,34],[19,36]] [(47,8),(57,1),(79,1)] (by decide)

abbrev s638 := fs [2,3,5,6,8,9,15,16,18,19,34,36,40,42,45,47,55,57,58,59,62,63,73,77,79,80,81]

theorem n432 : ForcedUpper s634 s638 19 :=
  branch 2 [(5,2,8)] n430 n431 (by decide)

abbrev s639 := fs [8,40,64]

abbrev s640 := fs [2,3,5,6,8,9,15,18,19,34,40,42,45,47,55,57,58,59,63,64,73,77,79,80]

theorem n433 : ForcedUpper s639 s640 19 :=
  forced_leaf_upper [[2,5],[3,77],[55,73]] [(47,16),(57,1)] (by decide)

abbrev s641 := fs [8,40,64,81]

abbrev s642 := fs [2,3,5,6,8,9,15,18,19,34,40,42,45,55,57,58,59,63,64,73,77,79,80,81]

theorem n434 : ForcedUpper s641 s642 19 :=
  forced_leaf_upper [[2,5],[3,42],[45,63],[55,73],[79,80]] [] (by decide)

abbrev s643 := fs [2,3,5,6,8,9,15,18,19,34,40,42,45,47,55,57,58,59,63,64,73,77,79,80,81]

theorem n435 : ForcedUpper s639 s643 19 :=
  branch 81 [(47,64,81)] n433 n434 (by decide)

abbrev s644 := fs [8,40,62,64]

abbrev s645 := fs [2,3,5,6,8,9,15,19,34,40,42,45,47,55,57,58,59,62,64,73,77,79,80,81]

theorem n436 : ForcedUpper s644 s645 19 :=
  forced_leaf_upper [[2,5],[3,77],[6,34],[45,79],[55,73]] [] (by decide)

abbrev s646 := fs [2,3,5,6,8,9,15,18,19,34,40,42,45,47,55,57,58,59,62,63,64,73,77,79,80,81]

theorem n437 : ForcedUpper s639 s646 19 :=
  branch 62 [(18,40,62),(63,62,64)] n435 n436 (by decide)

abbrev s647 := fs [2,3,5,6,8,9,15,16,18,19,34,36,40,42,45,47,55,57,58,59,62,63,64,73,77,79,80,81]

theorem n438 : ForcedUpper s634 s647 19 :=
  branch 64 [(16,40,64),(36,8,64)] n432 n437 (by decide)

abbrev s648 := fs [1,8,40]

abbrev s649 := fs [1,2,3,5,6,8,9,16,18,19,34,36,40,42,45,47,55,57,58,59,62,63,64,73,77,80,81]

theorem n439 : ForcedUpper s648 s649 19 :=
  forced_leaf_upper [[2,3,5],[16,64],[18,62]] [(34,23),(36,11),(55,4),(73,4)] (by decide)

end InternalThree.ForcedN81C19


namespace InternalThree.ForcedN81C19

open IndependenceCertificate

abbrev s650 := fs [1,2,3,5,6,8,9,15,16,18,19,34,36,40,42,45,47,55,57,58,59,62,63,64,73,77,79,80,81]

theorem n440 : ForcedUpper s634 s650 19 :=
  branch 1 [(15,1,8),(79,1,40)] n438 n439 (by decide)

abbrev s651 := fs [8,40,76]

abbrev s652 := fs [1,2,3,5,6,8,9,15,16,18,19,34,36,40,45,47,55,57,59,62,63,64,73,76,77,80,81]

theorem n441 : ForcedUpper s651 s652 19 :=
  forced_leaf_upper [[1,15],[2,5],[3,77],[16,64],[18,47],[34,55]] [(9,27),(45,14)] (by decide)

abbrev s653 := fs [8,40,76,79]

abbrev s654 := fs [2,3,5,6,8,9,15,16,18,19,34,36,40,45,47,55,57,59,62,63,64,76,77,79,80,81]

theorem n442 : ForcedUpper s653 s654 19 :=
  forced_leaf_upper [[2,5],[3,77],[15,47],[16,64],[34,55],[45,62],[80,81]] [] (by decide)

abbrev s655 := fs [1,2,3,5,6,8,9,15,16,18,19,34,36,40,45,47,55,57,59,62,63,64,73,76,77,79,80,81]

theorem n443 : ForcedUpper s651 s655 19 :=
  branch 79 [(1,40,79),(73,76,79)] n441 n442 (by decide)

abbrev s656 := fs [1,2,3,5,6,8,9,15,16,18,19,34,36,40,42,45,47,55,57,58,59,62,63,64,73,76,77,79,80,81]

theorem n444 : ForcedUpper s634 s656 19 :=
  branch 76 [(42,8,76),(58,40,76)] n440 n443 (by decide)

abbrev s657 := fs [8,40,74]

abbrev s658 := fs [1,2,3,5,8,9,15,16,18,19,34,36,40,42,45,47,55,58,59,62,63,64,73,74,76,77,79,80,81]

theorem n445 : ForcedUpper s657 s658 19 :=
  forced_leaf_upper [[1,15],[2,5],[16,45],[18,62],[36,55],[42,58,76],[77,80]] [(9,25),(47,16)] (by decide)

abbrev s659 := fs [1,2,3,5,6,8,9,15,16,18,19,34,36,40,42,45,47,55,57,58,59,62,63,64,73,74,76,77,79,80,81]

theorem n446 : ForcedUpper s634 s659 19 :=
  branch 74 [(6,40,74),(57,40,74)] n444 n445 (by decide)

abbrev s660 := fs [8,10,40]

abbrev s661 := fs [1,2,3,5,8,10,15,16,18,19,34,36,40,42,45,47,55,57,58,59,62,63,64,73,74,76,77,79,80,81]

theorem n447 : ForcedUpper s660 s661 19 :=
  forced_leaf_upper [[1,19],[2,18],[3,77],[5,15],[16,64],[34,58],[36,62],[42,76],[45,80],[57,74]] [(55,4)] (by decide)

abbrev s662 := fs [1,2,3,5,6,8,9,10,15,16,18,19,34,36,40,42,45,47,55,57,58,59,62,63,64,73,74,76,77,79,80,81]

theorem n448 : ForcedUpper s634 s662 19 :=
  branch 10 [(6,8,10),(9,8,10)] n446 n447 (by decide)

abbrev s663 := fs [8,35,40]

abbrev s664 := fs [1,2,3,5,6,8,9,10,15,16,18,19,34,35,36,40,42,47,55,57,58,59,63,64,73,74,76,77,79,80,81]

theorem n449 : ForcedUpper s663 s664 19 :=
  forced_leaf_upper [[1,18],[2,5],[3,19],[6,74],[9,10],[15,55],[16,64],[34,36],[42,76],[47,59],[57,79],[58,81]] [] (by decide)

abbrev s665 := fs [1,2,3,5,6,8,9,10,15,16,18,19,34,35,36,40,42,45,47,55,57,58,59,62,63,64,73,74,76,77,79,80,81]

theorem n450 : ForcedUpper s634 s665 19 :=
  branch 35 [(45,35,40),(62,8,35)] n448 n449 (by decide)

abbrev s666 := fs [8,40,44]

abbrev s667 := fs [1,2,3,5,6,8,9,10,15,16,18,19,34,35,40,44,45,47,55,57,58,59,62,63,64,73,74,76,77,79,81]

theorem n451 : ForcedUpper s666 s667 19 :=
  forced_leaf_upper [[1,79],[2,5],[3,77],[6,10],[15,73],[16,64],[18,62],[35,45],[57,74],[58,76]] [(9,25),(47,8)] (by decide)

abbrev s668 := fs [1,2,3,5,6,8,9,10,15,16,18,19,34,35,36,40,42,44,45,47,55,57,58,59,62,63,64,73,74,76,77,79,80,81]

theorem n452 : ForcedUpper s634 s668 19 :=
  branch 44 [(36,40,44),(42,40,44),(80,8,44)] n450 n451 (by decide)

abbrev s669 := fs [1,2,3,5,6,8,9,10,15,16,18,19,24,34,35,36,40,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n453 : ForcedUpper s482 s669 19 :=
  branch 8 [(24,8,40),(72,8,40)] n429 n452 (by decide)

theorem n454 : ForcedUpper ∅ s669 19 :=
  branch 40 [] n328 n453 (by decide)

abbrev s670 := fs [41]

abbrev s671 := fs [1,2,5,6,9,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,59,62,63,64,72,74,76,79,80,81]

theorem n455 : ForcedUpper s670 s671 19 :=
  forced_leaf_upper [[1,81],[2,80],[6,76],[18,64],[19,63],[24,58]] [(5,37),(9,25),(15,21),(16,28),(35,10)] (by decide)

abbrev s672 := fs [3,41]

abbrev s673 := fs [1,2,3,5,6,9,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,59,62,63,64,72,74,76,80,81]

theorem n456 : ForcedUpper s672 s673 19 :=
  forced_leaf_upper [[1,5],[2,80],[6,76],[9,15],[18,64],[19,35],[24,45],[42,81]] [(16,28),(36,19),(57,1)] (by decide)

abbrev s674 := fs [1,2,3,5,6,9,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,59,62,63,64,72,74,76,79,80,81]

theorem n457 : ForcedUpper s670 s674 19 :=
  branch 3 [(79,3,41)] n455 n456 (by decide)

abbrev s675 := fs [10,41]

abbrev s676 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,59,62,63,64,74,76,79,80,81]

theorem n458 : ForcedUpper s675 s676 19 :=
  forced_leaf_upper [[1,81],[3,79],[5,15],[6,76],[18,64],[19,63],[24,58],[36,62],[42,74],[45,80]] [(2,7),(55,2)] (by decide)

abbrev s677 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,59,62,63,64,72,74,76,79,80,81]

theorem n459 : ForcedUpper s670 s677 19 :=
  branch 10 [(72,10,41)] n457 n458 (by decide)

abbrev s678 := fs [40,41]

abbrev s679 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,35,36,40,41,44,45,55,57,58,59,62,63,64,72,74,76,79,80,81]

theorem n460 : ForcedUpper s678 s679 19 :=
  forced_leaf_upper [[1,81],[2,80],[3,79],[6,76],[10,72],[16,64],[18,62],[19,63],[24,58],[35,45],[36,44],[57,74]] [(9,25)] (by decide)

abbrev s680 := fs [1,2,3,5,6,9,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,57,58,59,62,63,64,72,74,76,79,80,81]

theorem n461 : ForcedUpper s670 s680 19 :=
  branch 40 [(42,40,41)] n459 n460 (by decide)

abbrev s681 := fs [8,41]

abbrev s682 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,59,62,63,64,72,76,79,81]

theorem n462 : ForcedUpper s681 s682 19 :=
  forced_leaf_upper [[1,15],[2,5],[3,79],[6,76],[16,24],[18,64],[19,63],[35,62]] [(9,36),(44,14),(55,2)] (by decide)

abbrev s683 := fs [8,41,80]

abbrev s684 := fs [1,3,5,6,8,9,15,16,18,19,24,34,35,36,41,42,45,55,57,58,59,62,63,64,72,76,79,80,81]

theorem n463 : ForcedUpper s683 s684 19 :=
  forced_leaf_upper [[1,15],[3,79],[6,76],[16,24],[18,64],[19,63],[34,57],[35,62],[36,58]] [(9,36)] (by decide)

abbrev s685 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,59,62,63,64,72,76,79,80,81]

theorem n464 : ForcedUpper s681 s685 19 :=
  branch 80 [(2,41,80),(44,8,80)] n462 n463 (by decide)

abbrev s686 := fs [8,40,41]

abbrev s687 := fs [1,2,3,5,6,8,9,15,16,18,19,34,35,36,40,41,44,45,55,57,58,59,62,63,64,76,79,80,81]

theorem n465 : ForcedUpper s686 s687 19 :=
  forced_leaf_upper [[1,15],[2,5],[3,79],[6,76],[16,64],[18,62],[19,63],[35,45],[44,80]] [(9,25)] (by decide)

abbrev s688 := fs [1,2,3,5,6,8,9,15,16,18,19,24,34,35,36,40,41,42,44,45,55,57,58,59,62,63,64,72,76,79,80,81]

theorem n466 : ForcedUpper s681 s688 19 :=
  branch 40 [(24,8,40),(42,40,41),(72,8,40)] n464 n465 (by decide)

abbrev s689 := fs [8,10,41]

abbrev s690 := fs [1,2,3,5,8,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,57,58,59,62,63,64,76,79,80,81]

theorem n467 : ForcedUpper s689 s690 19 :=
  forced_leaf_upper [[1,81],[3,79],[5,15],[16,24],[18,64],[19,63],[34,58],[36,62],[42,76],[44,80]] [(55,2)] (by decide)

abbrev s691 := fs [1,2,3,5,6,8,9,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,57,58,59,62,63,64,72,76,79,80,81]

theorem n468 : ForcedUpper s681 s691 19 :=
  branch 10 [(6,8,10),(9,8,10),(72,10,41)] n466 n467 (by decide)

abbrev s692 := fs [1,2,3,5,6,8,9,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,57,58,59,62,63,64,72,74,76,79,80,81]

theorem n469 : ForcedUpper s670 s692 19 :=
  branch 8 [(74,8,41)] n461 n468 (by decide)

abbrev s693 := fs [41,77]

abbrev s694 := fs [1,2,3,6,8,9,15,16,18,19,34,35,36,41,42,44,45,55,57,58,62,63,64,72,74,76,77,79]

theorem n470 : ForcedUpper s693 s694 19 :=
  forced_leaf_upper [[3,79],[6,76],[8,74],[18,64],[19,63]] [(2,7),(15,21),(35,10),(44,14)] (by decide)

abbrev s695 := fs [24,41,77]

abbrev s696 := fs [1,2,3,6,8,9,15,16,18,19,24,34,35,36,41,42,44,45,55,57,62,63,64,72,74,76,77,79]

theorem n471 : ForcedUpper s695 s696 19 :=
  forced_leaf_upper [[3,79],[6,42],[8,16],[18,64],[19,63],[34,44]] [(15,21),(35,10),(72,2)] (by decide)

abbrev s697 := fs [1,2,3,6,8,9,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,62,63,64,72,74,76,77,79]

theorem n472 : ForcedUpper s693 s697 19 :=
  branch 24 [(58,24,41)] n470 n471 (by decide)

abbrev s698 := fs [10,41,77]

abbrev s699 := fs [1,2,3,9,10,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,62,63,64,74,76,77,79]

theorem n473 : ForcedUpper s698 s699 19 :=
  forced_leaf_upper [[1,19],[3,79],[18,64],[24,58],[36,62],[42,74]] [(2,7),(34,21)] (by decide)

abbrev s700 := fs [8,10,41,77]

abbrev s701 := fs [1,2,3,8,10,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,62,63,64,76,77,79]

theorem n474 : ForcedUpper s700 s701 19 :=
  forced_leaf_upper [[1,15],[2,18],[3,79],[16,24],[19,63],[34,58],[42,76]] [] (by decide)

abbrev s702 := fs [1,2,3,8,9,10,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,62,63,64,74,76,77,79]

theorem n475 : ForcedUpper s698 s702 19 :=
  branch 8 [(9,8,10),(74,8,41)] n473 n474 (by decide)

abbrev s703 := fs [6,10,41,77]

abbrev s704 := fs [1,3,6,9,10,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,62,63,64,74,77,79]

theorem n476 : ForcedUpper s703 s704 19 :=
  forced_leaf_upper [[1,19],[3,9],[15,24],[18,64],[34,58],[36,62],[42,74]] [] (by decide)

abbrev s705 := fs [1,2,3,6,8,9,10,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,62,63,64,74,76,77,79]

theorem n477 : ForcedUpper s698 s705 19 :=
  branch 6 [(2,6,10),(8,6,10),(76,6,41)] n475 n476 (by decide)

abbrev s706 := fs [1,2,3,6,8,9,10,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,62,63,64,72,74,76,77,79]

theorem n478 : ForcedUpper s693 s706 19 :=
  branch 10 [(72,10,41)] n472 n477 (by decide)

abbrev s707 := fs [41,77,81]

abbrev s708 := fs [2,3,6,8,9,10,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,62,64,72,74,76,77,81]

theorem n479 : ForcedUpper s707 s708 19 :=
  forced_leaf_upper [[3,42],[6,76],[8,74],[9,45],[10,72],[18,64],[24,58]] [(2,17),(15,20)] (by decide)

end InternalThree.ForcedN81C19


namespace InternalThree.ForcedN81C19

open IndependenceCertificate

abbrev s709 := fs [41,63,77,81]

abbrev s710 := fs [2,3,6,8,9,10,15,16,18,24,34,35,36,41,42,44,55,57,58,62,63,64,74,76,77,81]

theorem n480 : ForcedUpper s709 s710 19 :=
  forced_leaf_upper [[3,42],[6,76],[8,74],[9,36],[18,64],[35,58]] [(24,10)] (by decide)

abbrev s711 := fs [2,3,6,8,9,10,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,62,63,64,72,74,76,77,81]

theorem n481 : ForcedUpper s707 s711 19 :=
  branch 63 [(19,41,63),(45,63,81),(72,63,81)] n479 n480 (by decide)

abbrev s712 := fs [1,2,3,6,8,9,10,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,62,63,64,72,74,76,77,79,81]

theorem n482 : ForcedUpper s693 s712 19 :=
  branch 81 [(1,41,81),(79,77,81)] n478 n481 (by decide)

abbrev s713 := fs [41,77,80]

abbrev s714 := fs [1,3,6,8,9,10,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,62,63,64,72,76,77,79,80,81]

theorem n483 : ForcedUpper s713 s714 19 :=
  forced_leaf_upper [[1,81],[3,79],[6,76],[10,45],[18,64],[19,63],[34,57],[36,58],[44,62]] [(8,8),(15,20)] (by decide)

abbrev s715 := fs [1,2,3,6,8,9,10,15,16,18,19,24,34,35,36,41,42,44,45,55,57,58,62,63,64,72,74,76,77,79,80,81]

theorem n484 : ForcedUpper s693 s715 19 :=
  branch 80 [(2,41,80),(74,77,80)] n482 n483 (by decide)

abbrev s716 := fs [40,41,77]

abbrev s717 := fs [1,2,6,8,9,10,15,16,18,19,24,34,35,36,40,41,44,45,55,57,58,62,63,64,72,74,76,77,79,80,81]

theorem n485 : ForcedUpper s716 s717 19 :=
  forced_leaf_upper [[1,79,81],[2,80],[8,24],[10,72],[16,64],[18,62],[19,63],[35,45],[36,44],[57,74],[58,76]] [] (by decide)

abbrev s718 := fs [1,2,3,6,8,9,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,57,58,62,63,64,72,74,76,77,79,80,81]

theorem n486 : ForcedUpper s693 s718 19 :=
  branch 40 [(3,40,77),(42,40,41)] n484 n485 (by decide)

abbrev s719 := fs [1,2,3,5,6,8,9,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,57,58,59,62,63,64,72,74,76,77,79,80,81]

theorem n487 : ForcedUpper s670 s719 19 :=
  branch 77 [(5,41,77),(59,41,77)] n469 n486 (by decide)

abbrev s720 := fs [41,73]

abbrev s721 := fs [1,2,3,5,6,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,58,59,62,63,73,74,79,80,81]

theorem n488 : ForcedUpper s720 s721 19 :=
  forced_leaf_upper [[1,81],[2,80],[3,79],[15,44],[19,63],[24,58],[40,42],[45,59]] [(6,28),(36,19)] (by decide)

abbrev s722 := fs [8,41,73]

abbrev s723 := fs [1,2,3,5,6,8,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,58,59,62,63,73,79,80,81]

theorem n489 : ForcedUpper s722 s723 19 :=
  forced_leaf_upper [[1,81],[2,5],[3,79],[6,10],[15,44],[16,24],[19,63],[35,62],[40,42],[45,59]] [] (by decide)

abbrev s724 := fs [1,2,3,5,6,8,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,58,59,62,63,73,74,79,80,81]

theorem n490 : ForcedUpper s720 s724 19 :=
  branch 8 [(74,8,41)] n488 n489 (by decide)

abbrev s725 := fs [41,73,76]

abbrev s726 := fs [1,2,3,5,8,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,58,59,62,63,73,74,76,80,81]

theorem n491 : ForcedUpper s725 s726 19 :=
  forced_leaf_upper [[1,81],[2,80],[8,74],[15,44],[19,63],[24,58],[34,55],[40,42],[45,59]] [(10,26)] (by decide)

abbrev s727 := fs [1,2,3,5,6,8,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,58,59,62,63,73,74,76,79,80,81]

theorem n492 : ForcedUpper s720 s727 19 :=
  branch 76 [(6,41,76),(79,73,76)] n490 n491 (by decide)

abbrev s728 := fs [41,64,73]

abbrev s729 := fs [1,2,3,5,6,8,10,15,16,19,24,34,35,36,40,41,42,44,45,58,59,62,63,64,73,74,76,79,80,81]

theorem n493 : ForcedUpper s728 s729 19 :=
  forced_leaf_upper [[1,81],[2,80],[3,79],[6,35],[8,36],[15,44],[16,40],[19,63],[24,58],[45,59]] [(10,32)] (by decide)

abbrev s730 := fs [1,2,3,5,6,8,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,58,59,62,63,64,73,74,76,79,80,81]

theorem n494 : ForcedUpper s720 s730 19 :=
  branch 64 [(18,41,64),(55,64,73)] n492 n493 (by decide)

abbrev s731 := fs [41,72,73]

abbrev s732 := fs [1,2,3,5,6,8,15,16,18,19,24,34,35,36,40,41,42,45,55,58,59,62,63,72,73,79,80,81]

theorem n495 : ForcedUpper s731 s732 19 :=
  forced_leaf_upper [[1,81],[2,80],[3,79],[19,63],[24,58],[40,42],[45,59]] [(6,28),(15,20)] (by decide)

abbrev s733 := fs [41,72,73,76]

abbrev s734 := fs [1,2,3,5,8,15,16,18,19,24,34,35,36,40,41,42,45,55,58,59,62,63,72,73,76,81]

theorem n496 : ForcedUpper s733 s734 19 :=
  forced_leaf_upper [[1,81],[8,40,42],[18,45],[19,63],[24,58],[34,55]] [] (by decide)

abbrev s735 := fs [1,2,3,5,6,8,15,16,18,19,24,34,35,36,40,41,42,45,55,58,59,62,63,72,73,76,79,80,81]

theorem n497 : ForcedUpper s731 s735 19 :=
  branch 76 [(6,41,76),(79,73,76),(80,72,76)] n495 n496 (by decide)

abbrev s736 := fs [41,64,72,73]

abbrev s737 := fs [1,2,3,5,6,8,15,16,19,24,34,35,36,40,41,42,45,58,59,62,63,64,72,73,76,79,81]

theorem n498 : ForcedUpper s736 s737 19 :=
  forced_leaf_upper [[1,81],[3,79],[6,35],[8,36],[16,40],[19,63],[24,58],[45,59]] [] (by decide)

abbrev s738 := fs [1,2,3,5,6,8,15,16,18,19,24,34,35,36,40,41,42,45,55,58,59,62,63,64,72,73,76,79,80,81]

theorem n499 : ForcedUpper s731 s738 19 :=
  branch 64 [(18,41,64),(55,64,73),(80,64,72)] n497 n498 (by decide)

abbrev s739 := fs [41,44,72,73]

abbrev s740 := fs [1,2,3,5,6,8,18,19,24,34,35,36,40,41,42,44,45,55,59,62,63,64,72,73,76,79,80,81]

theorem n500 : ForcedUpper s739 s740 19 :=
  forced_leaf_upper [[1,81],[2,80],[3,79],[6,76],[19,63],[24,34],[36,40],[45,59],[55,64]] [] (by decide)

abbrev s741 := fs [1,2,3,5,6,8,15,16,18,19,24,34,35,36,40,41,42,44,45,55,58,59,62,63,64,72,73,76,79,80,81]

theorem n501 : ForcedUpper s731 s741 19 :=
  branch 44 [(15,44,73),(16,44,72),(58,44,72)] n499 n500 (by decide)

abbrev s742 := fs [1,2,3,5,6,8,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,58,59,62,63,64,72,73,74,76,79,80,81]

theorem n502 : ForcedUpper s720 s742 19 :=
  branch 72 [(10,41,72),(74,72,73)] n494 n501 (by decide)

abbrev s743 := fs [41,73,77]

abbrev s744 := fs [1,2,3,6,8,10,15,16,18,19,24,34,35,36,41,42,44,45,55,58,62,63,72,73,77,79,80]

theorem n503 : ForcedUpper s743 s744 19 :=
  forced_leaf_upper [[2,80],[3,79],[10,72],[15,44],[19,63],[24,58]] [(6,28),(35,10)] (by decide)

abbrev s745 := fs [41,73,76,77]

abbrev s746 := fs [1,2,3,8,10,15,16,18,19,24,34,35,36,41,42,44,45,55,58,62,63,72,73,76,77,80]

theorem n504 : ForcedUpper s745 s746 19 :=
  forced_leaf_upper [[2,80],[8,42],[10,72],[15,44],[19,63],[24,58],[34,55]] [] (by decide)

abbrev s747 := fs [1,2,3,6,8,10,15,16,18,19,24,34,35,36,41,42,44,45,55,58,62,63,72,73,76,77,79,80]

theorem n505 : ForcedUpper s743 s747 19 :=
  branch 76 [(6,41,76),(79,73,76)] n503 n504 (by decide)

abbrev s748 := fs [41,64,73,77]

abbrev s749 := fs [1,2,3,6,8,10,15,16,19,24,34,35,36,41,42,44,45,58,62,63,64,72,73,76,77,79,80]

theorem n506 : ForcedUpper s748 s749 19 :=
  forced_leaf_upper [[2,80],[3,79],[6,35],[8,36],[10,72],[15,44],[19,63],[24,58]] [] (by decide)

abbrev s750 := fs [1,2,3,6,8,10,15,16,18,19,24,34,35,36,41,42,44,45,55,58,62,63,64,72,73,76,77,79,80]

theorem n507 : ForcedUpper s743 s750 19 :=
  branch 64 [(18,41,64),(55,64,73)] n505 n506 (by decide)

abbrev s751 := fs [40,41,73,77]

abbrev s752 := fs [1,2,6,8,10,15,16,18,19,24,34,35,36,40,41,44,45,55,58,62,63,64,72,73,76,77,79,80]

theorem n508 : ForcedUpper s751 s752 19 :=
  forced_leaf_upper [[1,79],[2,80],[6,76],[15,44],[16,64],[18,62],[19,63],[24,58],[35,45]] [] (by decide)

abbrev s753 := fs [1,2,3,6,8,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,58,62,63,64,72,73,76,77,79,80]

theorem n509 : ForcedUpper s743 s753 19 :=
  branch 40 [(3,40,77),(42,40,41)] n507 n508 (by decide)

abbrev s754 := fs [41,73,74,77]

abbrev s755 := fs [1,2,3,6,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,58,62,63,64,73,74,76,77,79]

theorem n510 : ForcedUpper s754 s755 19 :=
  forced_leaf_upper [[3,40],[10,42],[15,44],[16,45],[18,64],[19,63],[24,58],[36,55],[76,79]] [] (by decide)

abbrev s756 := fs [1,2,3,6,8,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,58,62,63,64,72,73,74,76,77,79,80]

theorem n511 : ForcedUpper s743 s756 19 :=
  branch 74 [(8,41,74),(72,73,74),(80,74,77)] n509 n510 (by decide)

abbrev s757 := fs [1,2,3,5,6,8,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n512 : ForcedUpper s720 s757 19 :=
  branch 77 [(5,41,77),(59,41,77),(81,73,77)] n502 n511 (by decide)

abbrev s758 := fs [1,2,3,5,6,8,9,10,15,16,18,19,24,34,35,36,40,41,42,44,45,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n513 : ForcedUpper s670 s758 19 :=
  branch 73 [(9,41,73),(57,41,73)] n487 n512 (by decide)

abbrev s759 := fs [41,47]

abbrev s760 := fs [2,3,5,6,8,9,15,16,18,19,24,34,36,40,41,42,45,47,55,57,59,62,72,74,80,81]

theorem n514 : ForcedUpper s759 s760 19 :=
  forced_leaf_upper [[2,80],[8,74],[40,42]] [(3,6),(6,28),(18,27),(55,2)] (by decide)

abbrev s761 := fs [10,41,47]

abbrev s762 := fs [2,3,5,6,8,9,10,15,16,18,19,24,34,36,40,41,42,45,47,55,57,59,62,74,80,81]

theorem n515 : ForcedUpper s761 s762 19 :=
  forced_leaf_upper [[2,18],[5,15],[8,9],[36,62],[40,42],[45,80]] [(55,2)] (by decide)

abbrev s763 := fs [2,3,5,6,8,9,10,15,16,18,19,24,34,36,40,41,42,45,47,55,57,59,62,72,74,80,81]

theorem n516 : ForcedUpper s759 s763 19 :=
  branch 10 [(72,10,41)] n514 n515 (by decide)

abbrev s764 := fs [41,47,73]

abbrev s765 := fs [2,3,5,6,8,10,15,16,18,19,24,34,36,40,41,42,45,47,55,59,62,72,73,74,80,81]

theorem n517 : ForcedUpper s764 s765 19 :=
  forced_leaf_upper [[2,80],[40,42],[45,59],[72,74]] [(5,5),(6,28),(8,8)] (by decide)

abbrev s766 := fs [2,3,5,6,8,9,10,15,16,18,19,24,34,36,40,41,42,45,47,55,57,59,62,72,73,74,80,81]

theorem n518 : ForcedUpper s759 s766 19 :=
  branch 73 [(9,41,73),(57,41,73)] n516 n517 (by decide)

abbrev s767 := fs [41,47,79]

abbrev s768 := fs [2,5,6,8,9,10,16,18,19,24,34,36,40,41,42,45,47,55,57,59,62,72,73,74,79,80,81]

theorem n519 : ForcedUpper s767 s768 19 :=
  forced_leaf_upper [[5,42],[8,74],[9,73],[10,72],[45,62],[80,81]] [(2,16),(55,2)] (by decide)

end InternalThree.ForcedN81C19


namespace InternalThree.ForcedN81C19

open IndependenceCertificate

abbrev s769 := fs [2,3,5,6,8,9,10,15,16,18,19,24,34,36,40,41,42,45,47,55,57,59,62,72,73,74,79,80,81]

theorem n520 : ForcedUpper s759 s769 19 :=
  branch 79 [(3,41,79),(15,47,79)] n518 n519 (by decide)

abbrev s770 := fs [41,47,64]

abbrev s771 := fs [2,3,5,6,8,9,10,15,16,19,24,34,36,40,41,42,45,47,55,57,59,62,64,72,73,74,79,80]

theorem n521 : ForcedUpper s770 s771 19 :=
  forced_leaf_upper [[2,80],[8,74],[9,73],[10,72],[15,79],[40,42]] [(3,21),(6,28),(55,2)] (by decide)

abbrev s772 := fs [2,3,5,6,8,9,10,15,16,18,19,24,34,36,40,41,42,45,47,55,57,59,62,64,72,73,74,79,80,81]

theorem n522 : ForcedUpper s759 s772 19 :=
  branch 64 [(18,41,64),(81,47,64)] n520 n521 (by decide)

abbrev s773 := fs [41,47,58]

abbrev s774 := fs [2,3,5,6,8,9,15,16,18,19,34,40,41,42,45,47,55,58,59,62,72,73,74,79,80,81]

theorem n523 : ForcedUpper s773 s774 19 :=
  forced_leaf_upper [[2,80],[8,74],[9,73],[15,79],[40,42]] [(6,28),(18,27)] (by decide)

abbrev s775 := fs [41,47,58,64]

abbrev s776 := fs [2,3,5,6,8,9,15,16,19,34,40,41,42,45,47,55,58,59,62,64,72,73,74,79,80]

theorem n524 : ForcedUpper s775 s776 19 :=
  forced_leaf_upper [[2,80],[8,74],[15,79],[16,40],[55,73]] [(3,3)] (by decide)

abbrev s777 := fs [2,3,5,6,8,9,15,16,18,19,34,40,41,42,45,47,55,58,59,62,64,72,73,74,79,80,81]

theorem n525 : ForcedUpper s773 s777 19 :=
  branch 64 [(18,41,64),(81,47,64)] n523 n524 (by decide)

abbrev s778 := fs [41,47,57,58]

abbrev s779 := fs [2,3,5,6,8,9,15,16,18,19,34,40,41,42,45,47,55,57,58,62,64,72,74,79,80,81]

theorem n526 : ForcedUpper s778 s779 19 :=
  forced_leaf_upper [[15,79],[18,64],[34,80],[40,42,74]] [(2,3),(3,3)] (by decide)

abbrev s780 := fs [2,3,5,6,8,9,15,16,18,19,34,40,41,42,45,47,55,57,58,59,62,64,72,73,74,79,80,81]

theorem n527 : ForcedUpper s773 s780 19 :=
  branch 57 [(59,57,58),(73,41,57)] n525 n526 (by decide)

abbrev s781 := fs [10,41,47,58]

abbrev s782 := fs [2,3,5,6,8,9,10,15,16,18,19,40,41,42,45,47,55,57,58,59,62,64,73,74,79,80,81]

theorem n528 : ForcedUpper s781 s782 19 :=
  forced_leaf_upper [[3,79],[5,15],[6,8],[9,73],[18,64],[40,42],[45,80],[57,59]] [] (by decide)

abbrev s783 := fs [2,3,5,6,8,9,10,15,16,18,19,34,40,41,42,45,47,55,57,58,59,62,64,72,73,74,79,80,81]

theorem n529 : ForcedUpper s773 s783 19 :=
  branch 10 [(34,10,58),(72,10,41)] n527 n528 (by decide)

abbrev s784 := fs [2,3,5,6,8,9,10,15,16,18,19,24,34,36,40,41,42,45,47,55,57,58,59,62,64,72,73,74,79,80,81]

theorem n530 : ForcedUpper s759 s784 19 :=
  branch 58 [(24,41,58),(36,47,58)] n522 n529 (by decide)

abbrev s785 := fs [1,41,47]

abbrev s786 := fs [1,2,5,6,8,9,10,15,16,18,19,34,36,40,41,42,45,47,55,57,58,59,62,64,72,73,74,79,80]

theorem n531 : ForcedUpper s785 s786 19 :=
  forced_leaf_upper [[2,80],[5,9],[8,74],[10,19],[15,79],[18,64],[36,58],[40,42],[57,73]] [(6,28)] (by decide)

abbrev s787 := fs [1,3,41,47]

abbrev s788 := fs [1,3,6,8,9,10,15,16,18,19,34,36,40,41,42,45,47,55,57,58,59,62,64,72,73,74,80]

theorem n532 : ForcedUpper s787 s788 19 :=
  forced_leaf_upper [[6,9],[8,15],[10,19],[18,64],[36,58],[40,42],[57,73]] [(16,29)] (by decide)

abbrev s789 := fs [1,2,3,5,6,8,9,10,15,16,18,19,34,36,40,41,42,45,47,55,57,58,59,62,64,72,73,74,79,80]

theorem n533 : ForcedUpper s785 s789 19 :=
  branch 3 [(2,1,3),(5,1,3),(79,3,41)] n531 n532 (by decide)

abbrev s790 := fs [1,2,3,5,6,8,9,10,15,16,18,19,24,34,36,40,41,42,45,47,55,57,58,59,62,64,72,73,74,79,80,81]

theorem n534 : ForcedUpper s759 s790 19 :=
  branch 1 [(24,1,47),(81,1,41)] n530 n533 (by decide)

abbrev s791 := fs [41,47,76]

abbrev s792 := fs [1,2,3,5,8,9,10,15,16,19,24,34,36,40,41,45,47,55,57,59,62,64,73,74,76,80,81]

theorem n535 : ForcedUpper s791 s792 19 :=
  forced_leaf_upper [[1,24],[2,80],[8,74],[34,55],[57,73],[64,81]] [(3,6),(10,26)] (by decide)

abbrev s793 := fs [41,47,76,79]

abbrev s794 := fs [1,2,5,8,9,10,16,19,24,34,36,40,41,45,47,55,57,59,62,64,74,76,79,80,81]

theorem n536 : ForcedUpper s793 s794 19 :=
  forced_leaf_upper [[1,24],[2,80],[8,74],[34,55],[45,62],[64,81]] [] (by decide)

abbrev s795 := fs [1,2,3,5,8,9,10,15,16,19,24,34,36,40,41,45,47,55,57,59,62,64,73,74,76,79,80,81]

theorem n537 : ForcedUpper s791 s795 19 :=
  branch 79 [(3,41,79),(15,47,79),(73,76,79)] n535 n536 (by decide)

abbrev s796 := fs [41,47,72,76]

abbrev s797 := fs [1,2,3,5,8,9,15,16,19,24,34,36,40,41,45,47,55,57,59,62,64,72,73,76,79,81]

theorem n538 : ForcedUpper s796 s797 19 :=
  forced_leaf_upper [[1,24],[8,40],[15,79],[34,55],[57,73],[64,81]] [(2,7)] (by decide)

abbrev s798 := fs [1,2,3,5,8,9,10,15,16,19,24,34,36,40,41,45,47,55,57,59,62,64,72,73,74,76,79,80,81]

theorem n539 : ForcedUpper s791 s798 19 :=
  branch 72 [(10,41,72),(74,72,76),(80,72,76)] n537 n538 (by decide)

abbrev s799 := fs [41,47,58,76]

abbrev s800 := fs [1,2,3,5,8,9,10,15,16,19,34,41,45,47,55,57,58,59,62,64,72,73,74,76,79,80,81]

theorem n540 : ForcedUpper s799 s800 19 :=
  forced_leaf_upper [[2,80],[3,79],[8,74],[9,73],[10,72],[34,55],[57,59],[64,81]] [] (by decide)

abbrev s801 := fs [1,2,3,5,8,9,10,15,16,19,24,34,36,40,41,45,47,55,57,58,59,62,64,72,73,74,76,79,80,81]

theorem n541 : ForcedUpper s791 s801 19 :=
  branch 58 [(24,41,58),(36,47,58),(40,58,76)] n539 n540 (by decide)

abbrev s802 := fs [41,42,47,76]

abbrev s803 := fs [1,2,3,5,9,10,15,16,19,24,34,36,41,42,45,47,55,57,58,62,64,72,73,74,76,79,80,81]

theorem n542 : ForcedUpper s802 s803 19 :=
  forced_leaf_upper [[1,24],[2,80],[5,79],[9,73],[10,72,74],[34,55],[36,58],[64,81]] [] (by decide)

abbrev s804 := fs [1,2,3,5,8,9,10,15,16,19,24,34,36,40,41,42,45,47,55,57,58,59,62,64,72,73,74,76,79,80,81]

theorem n543 : ForcedUpper s791 s804 19 :=
  branch 42 [(8,42,76),(40,41,42),(59,42,76)] n541 n542 (by decide)

abbrev s805 := fs [1,2,3,5,6,8,9,10,15,16,18,19,24,34,36,40,41,42,45,47,55,57,58,59,62,64,72,73,74,76,79,80,81]

theorem n544 : ForcedUpper s759 s805 19 :=
  branch 76 [(6,41,76),(18,47,76)] n534 n543 (by decide)

abbrev s806 := fs [41,47,77]

abbrev s807 := fs [1,2,3,6,8,9,10,15,16,18,19,34,36,40,41,42,45,47,55,57,58,64,72,73,77,79,80]

theorem n545 : ForcedUpper s806 s807 19 :=
  forced_leaf_upper [[2,80],[10,72],[15,79],[18,64],[36,58],[40,42],[57,73]] [(3,3)] (by decide)

abbrev s808 := fs [41,47,76,77]

abbrev s809 := fs [1,2,3,8,9,10,15,16,19,34,36,40,41,42,45,47,55,57,58,64,72,73,76,77,79,80]

theorem n546 : ForcedUpper s808 s809 19 :=
  forced_leaf_upper [[2,80],[8,42],[9,73],[10,72],[15,79],[34,55],[36,58]] [] (by decide)

abbrev s810 := fs [1,2,3,6,8,9,10,15,16,18,19,34,36,40,41,42,45,47,55,57,58,64,72,73,76,77,79,80]

theorem n547 : ForcedUpper s806 s810 19 :=
  branch 76 [(6,41,76),(18,47,76)] n545 n546 (by decide)

abbrev s811 := fs [24,41,47,77]

abbrev s812 := fs [2,3,6,8,9,10,15,16,18,19,24,34,36,40,41,42,45,47,55,57,64,72,73,76,77,79,80]

theorem n548 : ForcedUpper s811 s812 19 :=
  forced_leaf_upper [[2,80],[3,45],[8,16],[10,72],[15,79],[18,64],[40,42],[57,73]] [] (by decide)

abbrev s813 := fs [1,2,3,6,8,9,10,15,16,18,19,24,34,36,40,41,42,45,47,55,57,58,64,72,73,76,77,79,80]

theorem n549 : ForcedUpper s806 s813 19 :=
  branch 24 [(1,24,47),(58,24,41)] n547 n548 (by decide)

abbrev s814 := fs [41,47,74,77]

abbrev s815 := fs [1,2,3,6,9,10,15,16,18,19,24,34,36,40,41,42,45,47,55,57,58,64,72,73,74,76,77,79]

theorem n550 : ForcedUpper s814 s815 19 :=
  forced_leaf_upper [[1,24],[6,76],[9,73],[10,42],[15,79],[16,45],[18,64],[36,55],[40,57]] [] (by decide)

abbrev s816 := fs [1,2,3,6,8,9,10,15,16,18,19,24,34,36,40,41,42,45,47,55,57,58,64,72,73,74,76,77,79,80]

theorem n551 : ForcedUpper s806 s816 19 :=
  branch 74 [(8,41,74),(80,74,77)] n549 n550 (by decide)

abbrev s817 := fs [41,47,77,81]

abbrev s818 := fs [2,3,6,8,9,10,15,16,18,19,24,34,36,40,41,42,45,47,55,57,58,72,74,76,77,80,81]

theorem n552 : ForcedUpper s817 s818 19 :=
  forced_leaf_upper [[2,80],[3,40,42],[8,74],[9,45],[10,72],[18,76],[36,58]] [] (by decide)

abbrev s819 := fs [1,2,3,6,8,9,10,15,16,18,19,24,34,36,40,41,42,45,47,55,57,58,64,72,73,74,76,77,79,80,81]

theorem n553 : ForcedUpper s806 s819 19 :=
  branch 81 [(1,41,81),(64,47,81),(73,77,81),(79,77,81)] n551 n552 (by decide)

abbrev s820 := fs [1,2,3,5,6,8,9,10,15,16,18,19,24,34,36,40,41,42,45,47,55,57,58,59,62,64,72,73,74,76,77,79,80,81]

theorem n554 : ForcedUpper s759 s820 19 :=
  branch 77 [(5,41,77),(59,41,77),(62,47,77)] n544 n553 (by decide)

abbrev s821 := fs [41,47,63]

abbrev s822 := fs [1,2,3,5,6,8,9,10,15,16,18,24,34,36,40,41,42,45,47,57,58,59,62,63,64,72,73,74,76,77,80,81]

theorem n555 : ForcedUpper s821 s822 19 :=
  forced_leaf_upper [[1,24],[2,80],[5,34],[8,74],[10,72],[18,76],[36,58],[40,42],[45,81],[57,73],[59,77],[62,64]] [(3,3)] (by decide)

abbrev s823 := fs [1,2,3,5,6,8,9,10,15,16,18,19,24,34,36,40,41,42,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n556 : ForcedUpper s759 s823 19 :=
  branch 63 [(19,41,63),(55,47,63),(79,47,63)] n554 n555 (by decide)

abbrev s824 := fs [1,2,3,5,6,8,9,10,15,16,18,19,24,34,35,36,40,41,42,44,45,47,55,57,58,59,62,63,64,72,73,74,76,77,79,80,81]

theorem n557 : ForcedUpper s670 s824 19 :=
  branch 47 [(35,41,47),(44,41,47)] n513 n556 (by decide)

theorem n558 : ForcedUpper ∅ s824 19 :=
  branch 41 [] n454 n557 (by decide)

abbrev support : Finset ℕ := s824

theorem upper : Upper support 19 := upper_of_forced n558

end InternalThree.ForcedN81C19

namespace InternalThree.ForcedN81C19

/-- The nineteen selected sites can be checked against the concrete support. -/
def attaining : Finset ℕ :=
  [1,2,5,6,15,16,18,19,42,45,55,57,58,62,63,73,76,77,80].toFinset

/-- Exact maximum over all subsets of the published 37-point support for N=81. -/
theorem greatest : IsGreatest
    {k : ℕ | ∃ T : Finset ℕ, T ⊆ support ∧ (T : Set ℕ).IsAPOfLengthFree (3 : ℕ) ∧ T.card = k}
    19 := by
  constructor
  · refine ⟨attaining, by decide, ?_, by decide⟩
    exact OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
      ((IndependenceCertificate.free_iff_no_progression attaining).mp (by decide))
  · rintro k ⟨T, hT, hf, rfl⟩
    apply upper T hT
    apply (IndependenceCertificate.free_iff_no_progression T).mpr
    exact OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide) hf

end InternalThree.ForcedN81C19


#print axioms InternalThree.ForcedN81C19.greatest
