import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2
import Mathlib

/-!
# A divisibility condition on possible counterexamples for Erdős 142

If the base-four extremal-density series fails to converge at a fixed progression
length at least three, there is a progression-free set with divergent reciprocal
sum whose sufficiently large elements are divisible by each prescribed positive
integer. In particular its gaps tend to infinity. The construction uses one
residue class modulo a growing factorial in each group of geometric blocks.

`FactorialTransfer.higher_iff` gives the resulting equivalent form of the
higher-length summability step. Proving that either side holds remains open here.

Developed by midnitefox for Left to Solve. The project import supplies the
finite extremizer, the correspondence with positive-step progressions, and the
summability bound for sets supported on separated blocks.
-/

namespace ResidueCounts

open Finset

/-- Some residue class contains at least the average number of points of a finite set. -/
theorem rich_class {S : Finset ℕ} {m : ℕ} (hm : 0 < m) :
    ∃ c < m, S.card ≤ m * (S.filter (fun x => x % m = c)).card := by
  let count (c : ℕ) := (S.filter (fun x => x % m = c)).card
  obtain ⟨c, hc, hmax⟩ := exists_max_image (range m) count ⟨0, mem_range.mpr hm⟩
  refine ⟨c, mem_range.mp hc, ?_⟩
  calc
    S.card = ∑ r ∈ range m, count r :=
      card_eq_sum_card_fiberwise (f := fun x : ℕ => x % m)
        (fun x _ => mem_range.mpr (Nat.mod_lt x hm))
    _ ≤ ∑ _r ∈ range m, count c := sum_le_sum hmax
    _ = m * count c := by simp

/-- Sliding one residue class less than one period to the right drops at most its last point. -/
theorem trim_class {S : Finset ℕ} {L m c t : ℕ} (_hm : 0 < m) (ht : t < m)
    (hS : ∀ x ∈ S, x ≤ L) :
    let C := S.filter (fun x => x % m = c)
    C.card ≤ (C.filter (fun x => x + t ≤ L)).card + 1 := by
  let C := S.filter (fun x => x % m = c)
  change C.card ≤ (C.filter (fun x => x + t ≤ L)).card + 1
  have tail {x : ℕ} (hx : x ∈ C.filter (fun y => ¬ y + t ≤ L)) :
      x ≤ L ∧ L < x + t ∧ x % m = c := by
    obtain ⟨hxC, hxL⟩ := mem_filter.mp hx
    obtain ⟨hxS, hxc⟩ := mem_filter.mp hxC
    exact ⟨hS x hxS, lt_of_not_ge hxL, hxc⟩
  have hone : (C.filter (fun x => ¬ x + t ≤ L)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxL, hxt, hxc⟩ := tail hx
    obtain ⟨hyL, hyt, hyc⟩ := tail hy
    have hxy : x ≡ y [MOD m] := hxc.trans hyc.symm
    exact le_antisymm (hxy.le_of_lt_add (by omega)) (hxy.symm.le_of_lt_add (by omega))
  have hsplit := card_filter_add_card_filter_not (s := C) (fun x => x + t ≤ L)
  omega

end ResidueCounts

namespace ResidueTranslate

lemma shift_free {k : ℕ} (hk : 0 < k) {S : Finset ℕ} (u : ℕ)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S.map (addLeftEmbedding u) := by
  rintro ⟨a, d, hd, hall⟩
  have hstart : a ∈ S.map (addLeftEmbedding u) := by simpa using hall 0 hk
  obtain ⟨a₀, _, he⟩ := Finset.mem_map.mp hstart
  change u + a₀ = a at he
  refine hfree ⟨a₀, d, hd, ?_⟩
  intro i hi
  obtain ⟨x, hx, hterm⟩ := Finset.mem_map.mp (hall i hi)
  change u + x = a + i * d at hterm
  have h : a₀ + i * d = x := by omega
  rwa [h]

lemma window {k L m : ℕ} (hk : 0 < k) (hm : 0 < m) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 L)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc (4 * L + 1) (5 * L) ∧
      (∀ x ∈ T, m ∣ x) ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T) ∧
      S.card ≤ m * (T.card + 1) := by
  classical
  obtain ⟨c, hc, hrich⟩ := ResidueCounts.rich_class (S := S) hm
  let r := (4 * L + c) % m
  let t := if r = 0 then 0 else m - r
  have hrlt : r < m := Nat.mod_lt _ hm
  have ht : t < m := by
    by_cases h : r = 0
    · simpa [t, h] using hm
    · simp only [t, if_neg h]
      omega
  have hdiv (x : ℕ) (hx : x % m = c) : m ∣ (4 * L + t) + x := by
    have hrem : (4 * L + x) % m = r := by
      dsimp [r]
      rw [Nat.add_mod (4 * L) x, Nat.add_mod (4 * L) c, hx, Nat.mod_eq_of_lt hc]
    have hz : ((4 * L + x) + t) % m = 0 := by
      rw [Nat.add_mod (4 * L + x) t, hrem, Nat.mod_eq_of_lt ht]
      by_cases h : r = 0
      · simp [t, h]
      · have hsum : r + t = m := by
          simp only [t, if_neg h]
          omega
        rw [hsum, Nat.mod_self]
    have he : (4 * L + t) + x = (4 * L + x) + t := by omega
    rw [he]
    exact Nat.dvd_of_mod_eq_zero hz
  let C := S.filter (fun x => x % m = c)
  let Q := C.filter (fun x => x + t ≤ L)
  have htrim : C.card ≤ Q.card + 1 :=
    ResidueCounts.trim_class (S := S) (L := L) (c := c) hm ht (fun x hx => (Finset.mem_Icc.mp (hS hx)).2)
  have hsub : Q ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hQ : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ Q := by
    rintro ⟨a, d, hd, hall⟩
    exact hfree ⟨a, d, hd, fun i hi => hsub (hall i hi)⟩
  let u := 4 * L + t
  refine ⟨Q.map (addLeftEmbedding u), ?_, ?_, shift_free hk u hQ, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    have hxpos := (Finset.mem_Icc.mp (hS (hsub hx))).1
    have hend : x + t ≤ L := (Finset.mem_filter.mp hx).2
    change 4 * L + t + x ∈ Finset.Icc (4 * L + 1) (5 * L)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    exact hdiv x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  · simpa only [Finset.card_map] using hrich.trans (Nat.mul_le_mul_left m htrim)

end ResidueTranslate

open Filter Finset

/-- The beginning of a block can be prescribed after its predecessor's end is known. -/
theorem OMA.divergent_series_blocks {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hdiv : ¬ Summable f) (mass : ℕ → ℝ) (late : ℕ → ℕ → ℕ) :
    ∃ cut : ℕ → ℕ, cut 0 = 0 ∧ StrictMono cut ∧
      ∀ h, let L := max (cut h + 1) (late h (cut h))
        L < cut (h + 1) ∧ mass h ≤ ∑ i ∈ Ico L (cut (h + 1)), f i := by
  have hinfty := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).mp hdiv
  have later (h L : ℕ) : ∃ R, L < R ∧ mass h ≤ ∑ i ∈ Ico L R, f i := by
    obtain ⟨R, hLR, hR⟩ := ((eventually_gt_atTop L).and
      (hinfty.eventually_ge_atTop (mass h + ∑ i ∈ range L, f i))).exists
    refine ⟨R, hLR, ?_⟩
    rw [sum_Ico_eq_sub f hLR.le]
    linarith only [hR]
  choose finish hfinish using later
  let cut : ℕ → ℕ := Nat.rec 0 (fun h n ↦ finish h (max (n + 1) (late h n)))
  have block (h : ℕ) := hfinish h (max (cut h + 1) (late h (cut h)))
  refine ⟨cut, rfl, strictMono_nat_of_lt_succ ?_, fun h ↦ block h⟩
  intro h
  exact (Nat.lt_succ_self (cut h)).trans_le
    ((le_max_left _ _).trans (block h).1.le)

/-- Subsets kept from arbitrarily late finite blocks force divergence if each keeps unit mass. -/
theorem OMA.not_summable_of_late_blocks {g : ℕ → ℝ} (s : ℕ → Finset ℕ)
    (late : ∀ h i, i ∈ s h → h ≤ i) (mass : ∀ h, 1 ≤ ∑ i ∈ s h, g i) :
    ¬ Summable g := by
  intro hg
  obtain ⟨u, hu⟩ := (summable_iff_vanishing_norm.mp hg) 1 zero_lt_one
  let h := u.sup id + 1
  have hdis : Disjoint (s h) u := by
    apply Finset.disjoint_left.mpr
    intro i hi hui
    have hlo := late h i hi
    have hhi : i ≤ u.sup id := Finset.le_sup (f := id) hui
    dsimp [h] at hlo
    omega
  have hsmall := hu (s h) hdis
  rw [Real.norm_of_nonneg (by linarith only [mass h])] at hsmall
  exact (not_lt_of_ge (mass h)) hsmall

open scoped BigOperators
open Finset

namespace ThinnedMass

/-- A translated block pays at least its cardinality divided by its upper endpoint. -/
theorem single {j : ℕ} (T : Finset ℕ)
    (hT : T ⊆ Icc (4 * 4 ^ j + 1) (5 * 4 ^ j)) :
    T.card / (4 : ℝ) ^ j ≤ 5 * ∑ x ∈ T, ((x : ℝ)⁻¹) := by
  have hr (x : ℕ) (hx : x ∈ T) : 1 / (4 : ℝ)^j ≤ 5 * (x : ℝ)⁻¹ := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp (hT hx)
    have hpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hupper : (x : ℝ) ≤ 5 * (4 : ℝ)^j := by exact_mod_cast hu
    rw [← div_eq_mul_inv]
    exact (div_le_div_iff₀ (by positivity) hpos).2 (by linarith)
  simpa [Finset.mul_sum, div_eq_mul_inv, nsmul_eq_mul] using
    (sum_le_sum hr : ∑ _x ∈ T, 1 / (4 : ℝ)^j ≤ ∑ x ∈ T, 5 * (x : ℝ)⁻¹)

/-- The cost of discarding one element from each selected block is bounded independently
of the number of times the construction is applied. -/
theorem finite {J : Finset ℕ} (m : ℕ) (hm : 0 < m) (s : ℕ → ℕ)
    (T : ℕ → Finset ℕ) (H : ℝ)
    (hcard : ∀ j ∈ J, s j ≤ m * ((T j).card + 1))
    (hT : ∀ j ∈ J, T j ⊆ Icc (4 * 4 ^ j + 1) (5 * 4 ^ j))
    (hlarge : (m : ℝ) * (5 * H + 2) ≤ ∑ j ∈ J, (s j : ℝ) / (4 : ℝ)^j) :
    H ≤ ∑ j ∈ J, ∑ x ∈ T j, (x : ℝ)⁻¹ := by
  have hgeo : (∑ j ∈ J, (1 / (4 : ℝ))^j) ≤ 2 := by
    have hh := (summable_geometric_of_lt_one (by norm_num : 0 ≤ 1 / (4 : ℝ)) (by norm_num)).sum_le_tsum J (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hh
    linarith
  have hh (j : ℕ) (hj : j ∈ J) : (s j : ℝ) / (4 : ℝ)^j ≤
      m * (5 * (∑ x ∈ T j, (x : ℝ)⁻¹) + (1 / (4 : ℝ))^j) := by
    have hc : (s j : ℝ) ≤ m * (((T j).card : ℝ) + 1) := by exact_mod_cast hcard j hj
    calc
      _ ≤ (m * (((T j).card : ℝ) + 1)) / (4 : ℝ)^j := div_le_div_of_nonneg_right hc (by positivity)
      _ = m * (((T j).card : ℝ) / (4 : ℝ)^j + (1 / (4 : ℝ))^j) := by rw [div_pow, one_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left (single _ (hT j hj)) _) (by positivity)
  have hsum := hlarge.trans (sum_le_sum hh)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hcancel := (mul_le_mul_iff_right₀ hm').mp hsum
  linarith

end ThinnedMass

namespace EventualDivisibility

open Filter

theorem eventually_dvd {cut : ℕ → ℕ} (hcut : StrictMono cut)
    {J : ℕ → Finset ℕ} {T : ℕ → ℕ → Finset ℕ}
    (hJ : ∀ h, J h ⊆ Finset.Ico (cut h + 1) (cut (h + 1)))
    (hT : ∀ h j, j ∈ J h → T h j ⊆ Finset.Icc (4 * 4 ^ j + 1) (5 * 4 ^ j))
    (hdiv : ∀ h j, j ∈ J h → ∀ x ∈ T h j, (h + 1).factorial ∣ x)
    {m : ℕ} (hm : 0 < m) :
    ∀ᶠ x : ℕ in atTop, x ∈ {y : ℕ | ∃ h, ∃ j ∈ J h, y ∈ T h j} → m ∣ x := by
  filter_upwards [eventually_gt_atTop (5 * 4 ^ cut m)] with x hx
  rintro ⟨h, j, hj, hmem⟩
  by_cases hlate : m ≤ h
  · exact (Nat.dvd_factorial hm (by omega : m ≤ h + 1)).trans (hdiv h j hj x hmem)
  · have hindex : j < cut (h + 1) := (Finset.mem_Ico.mp (hJ h hj)).2
    have hjm : j ≤ cut m := hindex.le.trans (hcut.monotone (by omega : h + 1 ≤ m))
    have hp : (4 : ℕ) ^ j ≤ 4 ^ cut m := pow_le_pow_right₀ (by decide) hjm
    have hbound : x ≤ 5 * 4 ^ j := (Finset.mem_Icc.mp (hT h j hj hmem)).2
    omega

end EventualDivisibility

namespace OMA

/-- Progressions of length at least three cannot cross the separated geometric windows.
The disjoint ranges of exponents assign each used window to a unique stage. -/
theorem band_free {k : ℕ} (hk : 3 ≤ k) {cut : ℕ → ℕ} (hcut : StrictMono cut)
    {J : ℕ → Finset ℕ} (hJ : ∀ h, J h ⊆ Finset.Ico (cut h + 1) (cut (h + 1)))
    {T : ℕ → ℕ → Finset ℕ}
    (hT : ∀ h j, j ∈ J h → T h j ⊆ Finset.Icc (4 * 4 ^ j + 1) (5 * 4 ^ j))
    (hf : ∀ h j, j ∈ J h → ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T h j) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, ∃ h, ∃ j ∈ J h, a + i * d ∈ T h j := by
  classical
  rintro ⟨a, d, hd, hall⟩
  choose! stage j hj hx using hall
  have gap {x y : ℕ} (h : x < y) : 4 * 4 ^ x ≤ 4 ^ y := by
    simpa [pow_succ'] using Nat.pow_le_pow_right (by decide : 0 < 4) h
  have bounds i (hi : i < k) :=
    Finset.mem_Icc.mp (hT (stage i) (j i) (hj i hi) (hx i hi))
  have triple i (hi : i + 2 < k) : j i = j (i + 1) ∧ j (i + 1) = j (i + 2) := by
    have := bounds i (by omega)
    have u := bounds (i + 1) (by omega)
    have v := bounds (i + 2) hi
    simp only [Nat.add_mul, one_mul] at u v
    rcases lt_trichotomy (j i) (j (i + 1)) with t|t|t <;>
      rcases lt_trichotomy (j (i + 1)) (j (i + 2)) with s|s|s <;>
      (try have := gap t) <;> (try have := gap s) <;> grind
  have same i (hi : i < k) : j i = j 0 := by
    induction i using Nat.twoStepInduction with
    | zero => rfl
    | one => grind [triple 0]
    | more i _ _ => grind [triple i]
  have uniqueStage {u v z : ℕ} (hu : z ∈ J u) (hv : z ∈ J v) : u = v := by
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_Ico.mp (hJ u hu)
    obtain ⟨hv₁, hv₂⟩ := Finset.mem_Ico.mp (hJ v hv)
    rcases lt_trichotomy u v with h | h | h
    · have := hcut.monotone (show u + 1 ≤ v by omega)
      omega
    · exact h
    · have := hcut.monotone (show v + 1 ≤ u by omega)
      omega
  have hzero : 0 < k := by omega
  apply hf (stage 0) (j 0) (hj 0 hzero)
  refine ⟨a, d, hd, fun i hi => ?_⟩
  have he := same i hi
  have hs := uniqueStage (he ▸ hj i hi : j 0 ∈ J (stage i)) (hj 0 hzero)
  simpa only [hs, he] using hx i hi

end OMA

open Finset

/-- Each stage consists of disjoint numerical bands, with no restriction on overlap between stages. -/
theorem OMA.not_summable_grouped_union (J : ℕ → Finset ℕ) (T : ℕ → ℕ → Finset ℕ)
    (late : ∀ h j, j ∈ J h → h ≤ j)
    (band : ∀ h j, j ∈ J h → T h j ⊆ Icc (4 * 4 ^ j + 1) (5 * 4 ^ j))
    (mass : ∀ h, 1 ≤ ∑ j ∈ J h, ∑ x ∈ T h j, (x : ℝ)⁻¹) :
    ¬ Summable (({x : ℕ | ∃ h, ∃ j ∈ J h, x ∈ T h j} : Set ℕ).indicator
      (fun x : ℕ ↦ (x : ℝ)⁻¹)) := by
  classical
  let A : Set ℕ := {x | ∃ h, ∃ j ∈ J h, x ∈ T h j}
  let stage (h : ℕ) := (J h).biUnion (T h)
  have ordered (h : ℕ) {i j : ℕ} (hi : i ∈ J h) (hj : j ∈ J h) (hlt : i < j) :
      Disjoint (T h i) (T h j) := by
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have hu := (Finset.mem_Icc.mp (band h i hi hxi)).2
    have hl := (Finset.mem_Icc.mp (band h j hj hxj)).1
    have hg : 4 * 4 ^ i ≤ 4 ^ j := by
      simpa [pow_succ'] using Nat.pow_le_pow_right (by decide : 0 < 4) hlt
    omega
  have disj (h : ℕ) : (↑(J h) : Set ℕ).PairwiseDisjoint (T h) := by
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ordered h hi hj hlt
    · exact (ordered h hj hi hgt).symm
  change ¬ Summable (A.indicator (fun x : ℕ ↦ (x : ℝ)⁻¹))
  apply OMA.not_summable_of_late_blocks stage
  · intro h x hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    have hlo := (Finset.mem_Icc.mp (band h j hj hxj)).1
    have hjpow : j < 4 ^ j := Nat.lt_pow_self (by decide)
    have := late h j hj
    omega
  · intro h
    calc
      1 ≤ ∑ j ∈ J h, ∑ x ∈ T h j, (x : ℝ)⁻¹ := mass h
      _ = ∑ x ∈ stage h, (x : ℝ)⁻¹ :=
        (Finset.sum_biUnion (f := fun x : ℕ ↦ (x : ℝ)⁻¹) (disj h)).symm
      _ = ∑ x ∈ stage h, A.indicator (fun x : ℕ ↦ (x : ℝ)⁻¹) x := by
        apply Finset.sum_congr rfl
        intro x hx
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
        exact (Set.indicator_of_mem (show x ∈ A from ⟨h, j, hj, hxj⟩) (fun n : ℕ ↦ (n : ℝ)⁻¹)).symm

namespace GapConsequence

open Filter

theorem eventually_separated {A : Set ℕ}
    (hA : ∀ m : ℕ, 0 < m → ∀ᶠ x : ℕ in atTop, x ∈ A → m ∣ x)
    {g : ℕ} (hg : 0 < g) :
    ∀ᶠ x : ℕ in atTop, x ∈ A → ∀ y ∈ A, x < y → x + g ≤ y := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hA g hg)
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro x hx hxA y hyA hxy
  have hd : g ∣ y - x :=
    (Nat.dvd_sub_iff_left hxy.le (hN x hx hxA)).mpr (hN y (hx.trans hxy.le) hyA)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hd
  omega

end GapConsequence

open Erdos142 Filter Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

namespace FactorialTransfer

/-- Failure of base-four summability produces a progression-free counterexample whose
sufficiently large elements are divisible by any prescribed positive integer. -/
theorem counterexample {k : ℕ} (hk : 3 ≤ k)
    (hd : ¬ Summable (fun j : ℕ ↦ (r k (4 ^ j) : ℝ) / (4 : ℝ)^j)) :
    ∃ A : Set ℕ, (∀ x ∈ A, ∃ j : ℕ, 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j) ∧
      (∀ m : ℕ, 0 < m → ∀ᶠ x : ℕ in atTop, x ∈ A → m ∣ x) ∧
      ¬ Summable (A.indicator (fun x : ℕ ↦ (x : ℝ)⁻¹)) ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  classical
  let f (j : ℕ) : ℝ := r k (4 ^ j) / (4 : ℝ)^j
  let m (h : ℕ) := (h+1).factorial
  have hm h : 0 < m h := Nat.factorial_pos _
  obtain ⟨cut, _, hmono, hcuts⟩ := OMA.divergent_series_blocks (f := f)
    (fun j ↦ by dsimp [f]; positivity) hd (fun h ↦ (m h : ℝ) * (5 * 1 + 2)) (fun _ _ ↦ 0)
  let J (h : ℕ) := Ico (cut h + 1) (cut (h+1))
  have hsum h : (m h : ℝ) * (5 * 1 + 2) ≤ ∑ j ∈ J h, f j := by
    simpa [J] using (hcuts h).2
  have make (h j : ℕ) : ∃ T : Finset ℕ, T ⊆ Icc (4 * 4^j + 1) (5 * 4^j) ∧
      (∀ x ∈ T, m h ∣ x) ∧ (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d∈T) ∧
      r k (4^j) ≤ m h * (T.card + 1) := by
    obtain ⟨S, hs, hf, hc⟩ := extremizer (by omega : 1 < k) (4^j)
    rw [← hc]
    exact ResidueTranslate.window (by omega) (hm h) S hs (no_positive_step (by omega) hf)
  choose T hT hdiv hfree hcount using make
  let A : Set ℕ := {x | ∃ h, ∃ j ∈ J h, x ∈ T h j}
  have hJ h : J h ⊆ Ico (cut h + 1) (cut (h+1)) := fun _ hx ↦ hx
  have hb h j (_ : j ∈ J h) := hT h j
  refine ⟨A, ?_, ?_, ?_, OMA.band_free hk hmono hJ hb (fun h j _ ↦ hfree h j)⟩
  · rintro x ⟨h,j,_,hx⟩
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hT h j hx)
    exact ⟨j,by omega,hu⟩
  · intro n hn
    exact EventualDivisibility.eventually_dvd hmono hJ hb (fun h j _ ↦ hdiv h j) hn
  · refine OMA.not_summable_grouped_union J T ?_ hb ?_
    · intro h j hj
      exact (hmono.id_le h).trans ((Nat.le_succ _).trans (mem_Ico.mp hj).1)
    · intro h
      exact ThinnedMass.finite (m h) (hm h) (fun j ↦ r k (4^j)) (T h) 1
        (fun j _ ↦ hcount h j) (hb h) (hsum h)

/-- Equivalent formulation of the desk's higher-length summability statement. -/
theorem higher_iff :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2.H3 ↔
    ∀ (k : ℕ), 5 ≤ k → ∀ A : Set ℕ,
      (∀ x ∈ A, ∃ j : ℕ, 4 * 4^j < x ∧ x ≤ 5 * 4^j) →
      (∀ m : ℕ, 0 < m → ∀ᶠ x : ℕ in atTop, x ∈ A → m ∣ x) →
      ¬ Summable (A.indicator (fun n : ℕ ↦ (n : ℝ)⁻¹)) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i*d ∈ A := by
  constructor
  · intro hall k hk A hb _ hd
    by_contra hno
    exact hd (summable_of_blocks (by omega) hb hno (hall k hk))
  · intro ht k hk
    by_contra hdiv
    obtain ⟨A,hb,hd,hs,hno⟩ := counterexample (by omega : 3 ≤ k) hdiv
    exact hno (ht k hk A hb hd hs)

end FactorialTransfer
