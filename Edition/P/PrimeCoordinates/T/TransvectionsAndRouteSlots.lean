/- Reading edition
Defines shears and swaps in LinearGroup p j, their pairExpansion identities, and eventual
disjointness of pairIndexSet. Under IsDense, WindowParams, and Good, closedLevelSet
depends only on SubFamily, moves equivariantly, and adds over disjoint sets.
-/

module

public import P.PrimeCoordinates.D.DigitPairApproximationAndFrobeniusBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

section Frames
omit [Fact p.Prime]
def shearMatrix (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : LinearGroup p j :=
  let t : LevelVector p j →ₗ[ZMod (p ^ (j + 1))] LevelVector p j :=
    (Finsupp.lapply a).smulRight (basisVector b) + (Finsupp.lapply c).smulRight (basisVector d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt]) (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩
theorem transvection_apply {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : LevelVector p j) :
    (shearMatrix p j h).1 x = x + (x a • basisVector b + x c • basisVector d) := rfl
def swapBasis (p j a b : ℕ) : LinearGroup p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩
theorem swapNodes_basis (a b l : ℕ) : (swapBasis p j a b).1 (basisVector l) = basisVector (Equiv.swap a b l) := by simp [swapBasis]

def shearToBase (p j i : ℕ) : LinearGroup p j := shearMatrix p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)
def shearFromBase (p j i : ℕ) : LinearGroup p j := shearMatrix p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)
def swapBaseWithPair (p j i : ℕ) : LinearGroup p j := swapBasis p j 0 (2 * i + 2) * swapBasis p j 1 (2 * i + 3)

theorem basisImage_mul (g h : LinearGroup p j) (l : ℕ) : basisImage (g * h) l = g.1 (basisImage h l) := rfl
theorem basisImage_shearToBase (i : ℕ) : basisImage (shearToBase p j i) (2 * i + 2) = basisVector 0 + basisVector (2 * i + 2) ∧
    basisImage (shearToBase p j i) (2 * i + 3) = basisVector 1 + basisVector (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → basisImage (shearToBase p j i) l = basisVector l :=
  ⟨by rw [add_comm (basisVector 0)]; simp [shearToBase, transvection_apply], by rw [add_comm (basisVector 1)]; simp [shearToBase, transvection_apply], fun l h h' => by
    simp [shearToBase, transvection_apply, h.symm, h'.symm]⟩
theorem basisImage_shearFromBase (i : ℕ) : basisImage (shearFromBase p j i) 0 = basisVector 0 + basisVector (2 * i + 2) ∧ basisImage (shearFromBase p j i) 1 = basisVector 1 + basisVector (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → basisImage (shearFromBase p j i) l = basisVector l :=
  ⟨by simp [shearFromBase, transvection_apply], by simp [shearFromBase, transvection_apply], fun l h h' => by
    simp [shearFromBase, transvection_apply, h.symm, h'.symm]⟩
theorem basisImage_swapBaseWithPair (i : ℕ) : basisImage (swapBaseWithPair p j i) 0 = basisVector (2 * i + 2) ∧ basisImage (swapBaseWithPair p j i) 1 = basisVector (2 * i + 3) ∧
    basisImage (swapBaseWithPair p j i) (2 * i + 2) = basisVector 0 ∧ basisImage (swapBaseWithPair p j i) (2 * i + 3) = basisVector 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → basisImage (swapBaseWithPair p j i) l = basisVector l := by
  simp +contextual [swapBaseWithPair, basisImage_mul, swapNodes_basis, Equiv.swap_apply_def]
end Frames

theorem rename_evenLinearForm (g : LinearGroup p j) (a : LevelVector p j) : rename2 (rho2 _ evenEmbedding g) (evenLinearForm a) = evenLinearForm (g.1 a) := rho_apply_linear_form evenEmbedding (two_le_prime_pow_succ p j) g a
def pairExpansion (g : LinearGroup p j) (a b : ℕ) : CoordBlock := ⟨rho2 _ evenEmbedding g, pairIndexSet p j a b⟩
theorem pairExpansion_is (g : LinearGroup p j) {a b : ℕ} (h : a ≠ b) : (pairExpansion g a b).Is (pair2 (evenLinearForm (basisImage g a)) (evenLinearForm (basisImage g b))) := by
  rw [CoordBlock.Is, ← rename_evenLinearForm, ← rename_evenLinearForm]
  exact (ker_rename (rho2 _ evenEmbedding g) (digitCoordPair p j a b)).trans (congrArg _ (generalPosition_pair h).is)
theorem pairExpansion_neg_eq_box (g : LinearGroup p j) {a b : ℕ} (h : a ≠ b) :
    (pairExpansion g a b).neg2 W = (coordinateExpansion evenEmbedding g a).neg2 W ⊞₂ (coordinateExpansion evenEmbedding g b).neg2 W :=
  (expansion_union_split (rho2 _ evenEmbedding g) (by simpa [evenPairIndex_inj] using h)).top_and_neg_decomposition.2.1
theorem nondegenerate_basis_pair (g : LinearGroup p j) {a b : ℕ} (h : a ≠ b) : Uniform2 (pair2 (evenLinearForm (basisImage g a)) (evenLinearForm (basisImage g b))) := by
  rw [← rename_evenLinearForm, ← rename_evenLinearForm]
  exact (generalPosition_pair h).uniform.rename2 _

theorem pairExpansion_shear_neg (i : ℕ) : (pairExpansion (shearToBase p j i) 0 1).neg2 W = coordinatePairCorrection W j (2 * i + 2) (2 * i + 3) := by
  have reindex2 : Renaming (rho2 _ evenEmbedding (shearToBase p j i)).1 (pairIndexSet p j 0 1 ∪ pairIndexSet p j (2 * i + 2) (2 * i + 3)) := by
    refine (rho_renaming_of_finite_support evenEmbedding (two_le_prime_pow_succ p j) (s := {2 * i + 2, 2 * i + 3}) fun l hl =>
      (basisImage_shearToBase i).2.2 l (fun e => hl (by simp [e])) fun e => hl (by simp [e])).mono ?_
    have s₁ := Finsupp.support_add (g₁ := (basisVector 0 : LevelVector p j)) (g₂ := basisVector (2 * i + 2))
    have s₂ := Finsupp.support_add (g₁ := (basisVector 1 : LevelVector p j)) (g₂ := basisVector (2 * i + 3))
    have s₃ := fun l : ℕ => Finsupp.support_single_subset (a := l) (b := (1 : ZMod (p ^ (j + 1))))
    rw [← (basisImage_shearToBase i).1] at s₁
    rw [← (basisImage_shearToBase i).2.1] at s₂
    intro n hn
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hn
    obtain ⟨l, rfl | rfl, rfl⟩ | ⟨l, ⟨_, rfl | rfl, hl⟩, rfl⟩ := hn
    · simp [pairIndexSet]
    · simp [pairIndexSet]
    · rcases Finset.mem_union.1 (s₁ hl) with h | h <;> simp [pairIndexSet, Finset.mem_singleton.1 (s₃ _ h)]
    · rcases Finset.mem_union.1 (s₂ hl) with h | h <;> simp [pairIndexSet, Finset.mem_singleton.1 (s₃ _ h)]
  have s := (expansion_union_split (rho2 _ evenEmbedding (shearToBase p j i))
    (disjoint_pairIndexSet (p := p) (j := j) (a := 0) (b := 1) (c := 2 * i + 2) (d := 2 * i + 3) (by omega))).top_and_neg_decomposition (W := W)
  rw [pairExpansion, s.2.2, ← pairExpansion, (pairExpansion_is _ (by omega)).top,
    CoordBlock.neg_eq_of_agreeOff_eq (B := ⟨_, _⟩) (B' := CoordBlock.ofFinset _) reindex2.move_coordinate_relations.2,
    copySupport_neg, (basisImage_shearToBase i).1, (basisImage_shearToBase i).2.1, evenLinearForm, evenLinearForm, linear_form_add, linear_form_add]
  rfl
theorem pairExpansion_shear_is_input (i : ℕ) : (pairExpansion (shearToBase p j i) 0 1).Is (digitCoordPair p j 0 1) := by
  have := pairExpansion_is (shearToBase p j i) zero_ne_one
  rwa [(basisImage_shearToBase i).2.2 0 (by omega) (by omega), (basisImage_shearToBase i).2.2 1 (by omega) (by omega)] at this

theorem coord_eq_iff {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : SampleDomain) : coord2 q l x = coord2 q l y ↔ x (digitIndex q l) = y (digitIndex q l) := by
  have : Setoid.ker (coord2 q l) x y ↔ agreeOn {digitIndex q l} x y := by rw [singleton_copySupport_is_coord hq l]; rfl
  exact this.trans ⟨fun e => congrFun e ⟨_, Finset.mem_singleton_self _⟩,
    fun e => funext fun ⟨n, hn⟩ => by obtain rfl := Finset.mem_singleton.1 hn; exact e⟩

theorem pairExpansion_agree_off {g : LinearGroup p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : basisImage g m = basisVector 0) (h₁ : basisImage g m' = basisVector 1)
    (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → basisImage g l = basisVector l) : (pairExpansion g 0 1).agreeOffRel = agreeOff (pairIndexSet p j m m') := by
  obtain ⟨d, hd⟩ := (finitaryLinearGroup.eventually_supportedOn g).exists
  have reindex2 := (rho_renaming_of_supportedOn evenEmbedding (two_le_prime_pow_succ p j) hd).inv2
  ext x y
  have named : ∀ l l', basisImage g l = basisVector l' → ((rho2 _ evenEmbedding g).1.symm x (evenPairIndex p j l) = (rho2 _ evenEmbedding g).1.symm y (evenPairIndex p j l) ↔
      x (evenPairIndex p j l') = y (evenPairIndex p j l')) := fun l l' e => by
    rw [← coord_eq_iff (two_le_prime_pow_succ p j), ← coord_eq_iff (two_le_prime_pow_succ p j), ← inputCoord_eq_coord, ← inputCoord_eq_coord]
    have := rename_evenLinearForm g (basisVector l)
    rw [show g.1 (basisVector l) = basisVector l' from e] at this
    rw [inputCoord, inputCoord, ← this]
    rfl
  have other : ∀ n, (∀ l, evenPairIndex p j l ≠ n) → ∀ z, (rho2 _ evenEmbedding g).1.symm z n = z n := fun n hn z =>
    congrFun (reindex2.1 z) ⟨n, fun h => let ⟨l, _, e⟩ := Finset.mem_image.1 h; hn l e⟩
  have hNotMemOfNe : ∀ a b n, (∀ l, evenPairIndex p j l ≠ n) → n ∉ pairIndexSet p j a b := fun a b n hn h =>
    (Finset.mem_union.1 h).elim (fun e => hn a (Finset.mem_singleton.1 e).symm) fun e =>
      hn b (Finset.mem_singleton.1 e).symm
  have mem : ∀ a b l, evenPairIndex p j l ∉ pairIndexSet p j a b ↔ l ≠ a ∧ l ≠ b := fun a b l => by simp [pairIndexSet, evenPairIndex_inj]
  refine ⟨fun e => funext fun n => ?_, fun e => funext fun n => ?_⟩ <;> obtain ⟨n, hn⟩ := n <;>
    by_cases hl : ∀ l, evenPairIndex p j l ≠ n
  · exact (other n hl x).symm.trans ((congrFun e ⟨n, hNotMemOfNe 0 1 n hl⟩).trans (other n hl y))
  · obtain ⟨l, rfl⟩ : ∃ l, evenPairIndex p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l 0 with rfl | l₀
    · exact (named m 0 h₀).1 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l₁
    · exact (named m' 1 h₁).1 (congrFun e ⟨_, (mem  _ _ _).2 (by omega)⟩)
    · exact (named l l (h l l₀ l₁ hn.1 hn.2)).1     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)
  · exact (other n hl x).trans ((congrFun e ⟨n, hNotMemOfNe m m' n hl⟩).trans (other n hl y).symm)
  · obtain ⟨l, rfl⟩ : ∃ l, evenPairIndex p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l m with rfl | l₀
    · exact (named l 0 h₀).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | l₁
    · exact (named l 1 h₁).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    · exact (named l l (h l hn.1 hn.2 l₀ l₁)).2     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)

omit [Fact p.Prime] in
theorem exists_disjoint_pairIndexSet (I : Finset CoordSlot) : ∃ m, ∀ i ≥ m, Disjoint (pairIndexSet p j (2 * i + 2) (2 * i + 3)) I := by
  refine ⟨I.sup Prod.snd, fun i hi => ?_⟩
  have : ∀ l, i < l → evenPairIndex p j l ∉ I := fun l hl h => by
    have : 2 * l ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) h
    omega
  simp [pairIndexSet, this (2 * i + 2) (by omega), this (2 * i + 3) (by omega)]

theorem signedCoordinateSum_single_neg (g : LinearGroup p j) (a : ℕ) (θ : ℝ≥0) :
    signedCoordinateSum W evenEmbedding g (Finsupp.single a (-(θ : ℝ))) = θ • (coordinateExpansion evenEmbedding g a).neg2 W := by
  rcases eq_or_ne θ 0 with rfl | h
  · simp [signedCoordinateSum, coneSum]
  · rw [signedCoordinateSum, Finsupp.support_single _ (by simpa using h), finsetBoxSum_eq_single (Finset.mem_singleton_self a) (by simp)]
    simp [level2, Real.toNNReal_of_nonpos]

def indicatorWeight3 (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)
theorem indicatorWeight_apply (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) : indicatorWeight3 s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [indicatorWeight3, Finsupp.finsetSum_apply, Finsupp.single_apply]
theorem indicatorWeight_pair {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) : indicatorWeight3 {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) :=
  Finset.sum_pair h
abbrev SubFamily (g : LinearGroup p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' s)
omit [Fact p.Prime] in
theorem subFamily_pair_eq_of_basisImage {g g' : LinearGroup p j} {a b a' b' : ℕ} (h : basisImage g a = basisImage g' a') (h' : basisImage g b = basisImage g' b') :
    SubFamily g {a, b} = SubFamily g' {a', b'} := by simp only [SubFamily, Finset.coe_pair, Set.image_pair, h, h']
omit [Fact p.Prime] in
theorem basisImage_mem_subFamily (g : LinearGroup p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : basisImage g l ∈ SubFamily g s := Submodule.subset_span ⟨l, h, rfl⟩
omit [Fact p.Prime] in
theorem subFamily_eq_of_mutual_mem {g g' : LinearGroup p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, basisImage g l ∈ SubFamily g' s') (h' : ∀ l ∈ s', basisImage g' l ∈ SubFamily g s) :
    SubFamily g s = SubFamily g' s' :=
  le_antisymm (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl))
    (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h' l hl))
def closedLevelSet (G : LevelFunction W j) (g : LinearGroup p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F := closure {x | EventuallyMatchesGrowth G g (indicatorWeight3 s ϱ) x}

theorem closedLevelSet.mem_growth_matching_closure {G : LevelFunction W j} {g : LinearGroup p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F} (h : x ∈ closedLevelSet G g s ϱ) : x ∈ growthMatchingClosure G g :=
  closure_mono (fun _ hx => by exact ⟨_, hx⟩) h
theorem mem_growth_closure_of_matches {G : LevelFunction W j} {g : LinearGroup p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : EventuallyMatchesGrowth G g β x) : x ∈ growthMatchingClosure G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParams p η l) {G : LevelFunction W j} (hG : Good D η l j G)
  {g g' : LinearGroup p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}
include h hG
theorem matches_growth_of_subFamily_eq (e : SubFamily g s = SubFamily g' s') (hx : EventuallyMatchesGrowth G g (indicatorWeight3 s ϱ) x) : EventuallyMatchesGrowth G g' (indicatorWeight3 s' ϱ) x :=
  hx.congr h hG (weightedSum_eq_of_span_eq h hG g g' s s' e ϱ _ _ (indicatorWeight_apply s ϱ) (indicatorWeight_apply s' ϱ))
theorem closedLevelSet.toFamily2 (e : SubFamily g s = SubFamily g' s') (hx : x ∈ closedLevelSet G g s ϱ) : x ∈ closedLevelSet G g' s' ϱ :=
  closure_mono (fun _ hx => matches_growth_of_subFamily_eq h hG e hx) hx
theorem closedLevelSet.move (hx : x ∈ closedLevelSet G g s ϱ) (g' : LinearGroup p j) : rho2 _ evenEmbedding g' • x ∈ closedLevelSet G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul _ (rho2 _ evenEmbedding g')).continuous hx fun _ hx => hx.move h hG g'
theorem closedLevelSet.box (hd : Disjoint s s') (hx : x ∈ closedLevelSet G g s ϱ) (hy : y ∈ closedLevelSet G g s' ϱ) : x ⊞₂ y ∈ closedLevelSet G g (s ∪ s') ϱ :=
  map_mem_closure₂ (f := (· ⊞₂ ·)) continuous_box hx hy fun _ hx _ hy => by
    rw [Set.mem_ofPred_eq, indicatorWeight3, Finset.sum_union hd]
    exact hx.box h hG hy

end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
