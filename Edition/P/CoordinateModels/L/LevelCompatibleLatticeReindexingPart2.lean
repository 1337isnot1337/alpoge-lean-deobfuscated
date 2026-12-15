/- Reading edition
Studies reindexing of finitely supported vectors and a weighted compatibility notion for
finitely generated submodules, showing it is stable under bottom, sums, joins, support
restrictions and weight-respecting linear maps.
-/

module

public import P.CoordinateModels.S.SupportedSubmodulesAndFiltersPart2

@[expose] public section

open Filter Finsupp
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ}

abbrev reindex2 (p m : ℕ) (r : ℕ → ℕ) : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m := Finsupp.lmapDomain _ _ r

theorem reindex_basisVector (r : ℕ → ℕ) (l : ℕ) : reindex2 p m r (basisVector l) = basisVector (r l) :=
  Finsupp.mapDomain_single

theorem reindex_comp (r r' : ℕ → ℕ) : reindex2 p m r ∘ₗ reindex2 p m r' = reindex2 p m (r ∘ r') :=
  (Finsupp.lmapDomain_comp _ _ r' r).symm

theorem reindex_comp_of_leftInverse {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) :
    reindex2 p m r ∘ₗ reindex2 p m r' = LinearMap.id := by
  rw [reindex_comp, show r ∘ r' = id from funext h]
  exact Finsupp.lmapDomain_id _ _

theorem map_reindex_le_supported {B : Condition p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ supportedOn p m S)
    (h : ∀ l ∈ S, r l ∈ T) : B.map (reindex2 p m r) ≤ supportedOn p m T :=
  (Submodule.map_mono hB).trans (map_supportedOn_le fun l hl => by rw [reindex_basisVector]; exact basisVector_mem_supportedOn (h l hl))

theorem le_supported_univ (B : Condition p m) : B ≤ supportedOn p m Set.univ :=
  fun _ _ => mem_supportedOn_iff.2 fun _ h => (h trivial).elim

theorem mem_supported_inter {S T : Set ℕ} {v : LevelVector p m} :
    v ∈ supportedOn p m (S ∩ T) ↔ v ∈ supportedOn p m S ∧ v ∈ supportedOn p m T := by
  rw [supportedOn, Finsupp.supported_inter, Submodule.mem_inf]

private theorem le_supportedOn_of_inter_subset {B : Condition p m} {S T U : Set ℕ} (hS : B ≤ supportedOn p m S) (hT : B ≤ supportedOn p m T)
    (h : ∀ l, l ∈ S → l ∈ T → l ∈ U) : B ≤ supportedOn p m U :=
  fun _ hWitness => supportedOn_mono (fun l hl => h l hl.1 hl.2) (mem_supported_inter.2 ⟨hS hWitness, hT hWitness⟩)

def respectsWeights (f : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (basisVector l) ∈ supportedOn p m {l' | w' l' = w l}

theorem respectsWeights_reindex {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : respectsWeights (reindex2 p m r) w w' :=
  fun l => by rw [reindex_basisVector]; exact basisVector_mem_supportedOn (h l)

theorem respectsWeights.sub2 {f g : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m} {w w' : ℕ → ℤ} (hf : respectsWeights f w w')
    (hg : respectsWeights g w w') : respectsWeights (f - g) w w' :=
  fun l => by rw [LinearMap.sub_apply]; exact sub_mem (hf l) (hg l)

theorem respectsWeights.smul {f : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m} {w w' : ℕ → ℤ} (hf : respectsWeights f w w')
    (c : ZMod (p ^ (m + 1))) : respectsWeights (c • f) w w' :=
  fun l => by rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : TorusOrbits m Ω κ}

namespace TorusOrbits
variable (X) in
def LatticeExpr (w : ℕ → ℤ) (B : Condition p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ supportedOn p m {l | k l = w l} → X.levelCompatible k B

namespace LatticeExpr
variable {w w' : ℕ → ℤ} {B B' : Condition p m} {f : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m}

theorem of_dist_le2 {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ supportedOn p m {l | k l = w l}) (h : X.levelCompatible k B) :
    X.LatticeExpr w B :=
  ⟨hB, fun _ e' => h.congr hB <|
    le_supportedOn_of_inter_subset e e' fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂.symm⟩

private theorem le_supportedOn_self_eq (k : ℕ →₀ ℤ) (B : Condition p m) : B ≤ supportedOn p m {l | k l = k l} :=
  (le_supported_univ B).trans (supportedOn_mono fun _ _ => rfl)

theorem of_base {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.levelCompatible k B) : X.LatticeExpr k B := of_dist_le2 hB (le_supportedOn_self_eq k B) h

theorem base_of_self {k : ℕ →₀ ℤ} (h : X.LatticeExpr k B) : X.levelCompatible k B := h.2 k (le_supportedOn_self_eq k B)

theorem congr (h : X.LatticeExpr w B) (e : B ≤ supportedOn p m {l | w l = w' l}) : X.LatticeExpr w' B :=
  ⟨h.1, fun _ e' => h.2 _ <|
    le_supportedOn_of_inter_subset e' e fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂.symm⟩

theorem of_le_const_level (hB : B.FG) {c : ℤ} (e : B ≤ supportedOn p m {l | w l = c}) : X.LatticeExpr w B :=
  ⟨hB, fun k e' => levelCompatible.of_homogeneous (.inl hB) <| homogeneous_of_le_grade (c := c) <|
    le_supportedOn_of_inter_subset (U := {l | k l = c}) e' e fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂⟩

theorem map_const_bot : X.LatticeExpr w ⊥ := of_le_const_level Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.LatticeExpr w B) (h' : X.LatticeExpr w' B) : X.LatticeExpr (w + w') B := by
  refine ⟨h.1, fun k hKMem3 => ?_⟩
  obtain ⟨s, hs⟩ := exists_finset_supportedOn_of_fg h.1
  obtain ⟨k₁, hk₁⟩ := exists_finsupp_eq_on_finset s w
  have h₂ := h'.2 (k - k₁) <| le_supportedOn_of_inter_subset hs hKMem3 fun l hl (e : k l = (w + w') l) => by
    simp [hk₁ l hl, e]
  simpa using (h.2 k₁ (hs.trans (supportedOn_mono hk₁))).add h₂

theorem cut2 (h : X.LatticeExpr w B) (T : Set ℕ) : X.LatticeExpr w (B ⊓ supportedOn p m T) := by
  classical
  refine ⟨fg_of_le2 h.1 inf_le_left, fun k hKMem3 => ?_⟩
  obtain ⟨s, hs⟩ := exists_finset_supportedOn_of_fg h.1
  obtain ⟨k₁, hk₁⟩ := exists_finsupp_eq_on_finset s w
  have hc := (h.2 k₁ (hs.trans (supportedOn_mono hk₁))).cut2 h.1 (s.filter (· ∉ T))
  have e : B ⊓ supportedOn p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ supportedOn p m T := by
    ext v
    simp only [Submodule.mem_inf, and_congr_right_iff, mem_supportedOn_iff]
    refine fun hWitness => ⟨fun H l hl => ?_, fun H l hl => H l fun hT => hl fun hF =>
      (Finset.mem_filter.1 hF).2 hT⟩
    by_cases hls : l ∈ s
    · exact H l fun hc => hc (Finset.mem_filter.2 ⟨hls, hl⟩)
    · exact mem_supportedOn_iff.1 (hs hWitness) l hls
  rw [e] at hc
  exact hc.congr (fg_of_le2 h.1 inf_le_left) <| le_supportedOn_of_inter_subset (inf_le_left.trans hs) hKMem3
    fun l hl (e : k l = w l) => (hk₁ l hl).trans e.symm

theorem map_of_disjoint_support_reweight (h : X.LatticeExpr w B) {s t : Finset ℕ} (hs : B ≤ supportedOn p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (basisVector l) ∈ supportedOn p m (t ∩ {l' | w' l' = w l})) : X.LatticeExpr w' (B.map f) := by
  classical
  obtain ⟨k, hk⟩ := exists_finsupp_eq_on_finset (s ∪ t) fun l => if l ∈ s then w l else w' l
  have hKEqWOnS : ∀ l ∈ s, k l = w l := fun l hl => by simp [hk l (Finset.mem_union_left t hl), hl]
  have hKEqWPrimeOnT : ∀ l ∈ t, k l = w' l := fun l hl => by
    simp [hk l (Finset.mem_union_right s hl), Finset.disjoint_right.1 d hl]
  have hft : ∀ l ∈ s, f (basisVector l) ∈ supportedOn p m t := fun l hl => supportedOn_mono Set.inter_subset_left (hf l hl)
  refine of_dist_le2 (h.1.map f) ((Submodule.map_mono hs).trans (map_supportedOn_le fun l hl =>
    supportedOn_mono hKEqWPrimeOnT (hft l hl))) (levelCompatible.map_of_disjoint_support h.1 hs
    (fun l hl => supportedOn_mono (Finset.disjoint_right.1 d) (hft l hl))
    (fun l hl => supportedOn_mono (fun x (hx : x ∈ (↑t : Set ℕ) ∩ {l' | w' l' = w l}) =>
      show k x = k l from (hKEqWPrimeOnT x hx.1).trans ((hx.2 : w' x = w l).trans (hKEqWOnS l hl).symm)) (hf l hl))
    (h.2 k (hs.trans (supportedOn_mono hKEqWOnS))))

theorem map (h : X.LatticeExpr w B) (hf : respectsWeights f w w') : X.LatticeExpr w' (B.map f) := by
  obtain ⟨s, hs⟩ := exists_finset_supportedOn_of_fg h.1
  set T := s.biUnion fun l => (f (basisVector l)).support
  set N := (s ∪ T).sup id + 1
  have lt : ∀ x ∈ s ∪ T, x < N := fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  have h₁ := h.map_of_disjoint_support_reweight (f := reindex2 p m (· + N)) (w' := fun l => w (l - N)) (t := s.image (· + N)) hs
    (Finset.disjoint_left.2 fun x hx hx' => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
      have := lt _ (Finset.mem_union_left T hx); omega)
    fun l hl => by
      rw [reindex_basisVector]
      exact basisVector_mem_supportedOn ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ := h₁.map_of_disjoint_support_reweight (f := f ∘ₗ reindex2 p m (· - N)) (w' := w') (s := s.image (· + N)) (t := T)
    (map_reindex_le_supported hs fun l hl => Finset.mem_image_of_mem _ hl)
    (Finset.disjoint_left.2 fun x hx hXMemRight => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have := lt _ (Finset.mem_union_right s hXMemRight); omega)
    fun l hl => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hl
      rw [LinearMap.comp_apply, reindex_basisVector, Nat.add_sub_cancel]
      exact mem_supported_inter.2 ⟨(Finsupp.mem_supported _ _).2 fun x hx =>
        Finset.mem_biUnion.2 ⟨y, hy, hx⟩, hf y⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc,
    reindex_comp_of_leftInverse (r := (· - N)) (r' := (· + N)) fun l => Nat.add_sub_cancel l N,
    LinearMap.comp_id] at h₂

theorem sup2 (h : X.LatticeExpr w B) (h' : X.LatticeExpr w B') : X.LatticeExpr w (B ⊔ B') := by
  have g₀ := h.map (respectsWeights_reindex (r := (2 * ·)) (w' := fun l => w (l / 2)) fun l =>
    congrArg w (by omega))
  have g₁ := h'.map (respectsWeights_reindex (r := (2 * · + 1)) (w' := fun l => w (l / 2)) fun l =>
    congrArg w (by omega))
  have d : Disjoint (B.map (reindex2 p m (2 * ·))) (B'.map (reindex2 p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported ((Set.disjoint_left (s := Set.range (2 * ·))
      (t := Set.range (2 * · + 1))).2 fun _ ⟨i, hi⟩ ⟨j, hj⟩ => by dsimp only at hi hj; omega)).mono
      (map_reindex_le_supported (le_supported_univ B) fun l _ => Set.mem_range_self l)
      (map_reindex_le_supported (le_supported_univ B') fun l _ => Set.mem_range_self l)
  have g : X.LatticeExpr (fun l => w (l / 2)) (B.map (reindex2 p m (2 * ·)) ⊔ B'.map (reindex2 p m (2 * · + 1))) :=
    ⟨g₀.1.sup g₁.1, fun k hKMem3 => (g₀.2 k (le_sup_left.trans hKMem3)).sup2 (.inl g₀.1) (.inl g₁.1) d
      (g₁.2 k (le_sup_right.trans hKMem3))⟩
  have := g.map (f := reindex2 p m (· / 2)) (w' := w) (respectsWeights_reindex fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp,
    reindex_comp_of_leftInverse (r := (· / 2)) (r' := (2 * ·)) fun _ => by omega,
    reindex_comp_of_leftInverse (r := (· / 2)) (r' := (2 * · + 1)) fun _ => by omega,
    Submodule.map_id, Submodule.map_id] at this

theorem supported_finset (s : Finset ℕ) : X.LatticeExpr w (supportedOn p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [supportedOn] using (map_const_bot : X.LatticeExpr w ⊥)
  | insert a s _ ih =>
    rw [supportedOn, Finset.coe_insert, Finsupp.supported_eq_span_single, Set.image_insert_eq,
      Submodule.span_insert, ← Finsupp.supported_eq_span_single]
    exact (of_le_const_level (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (basisVector_mem_supportedOn rfl))).sup2 ih
end LatticeExpr
end TorusOrbits
end AuxiliaryTheory.CoordinateModels
