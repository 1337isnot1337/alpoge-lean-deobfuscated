import RationalAbc.LocalEstimate.WeightSupport

/-!
# Integer weights with arbitrary support

Archive P.M36623. For a finitely generated submodule B and any integer
weight function w, test every finitely supported k agreeing with w on
the coordinates supporting B. It suffices to test one such k.

A linear map preserving weights from w to w′ carries regularity along. First
shift the finitely many source coordinates past both the source and
target supports. Map B into that fresh block, then apply the
original map after shifting back. Each individual step has disjoint
source and target supports, so RegularAt.map_off_coordinates applies.

For closure under binary joins, first put the two submodules
on even and odd coordinates and then merge by halving the index.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open Filter Finsupp
namespace LinearSystems.Coordinates.GaussianGrid

variable {p m : ℕ}

abbrev reindexCoordinates (p m : ℕ) (r : ℕ → ℕ) : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m := Finsupp.lmapDomain _ _ r

theorem reindexCoordinates_basis (r : ℕ → ℕ) (l : ℕ) : reindexCoordinates p m r (basisVector l) = basisVector (r l) := Finsupp.mapDomain_single

theorem reindexCoordinates_comp (r r' : ℕ → ℕ) : reindexCoordinates p m r ∘ₗ reindexCoordinates p m r' = reindexCoordinates p m (r ∘ r') := (Finsupp.lmapDomain_comp _ _ _ _).symm

theorem reindexCoordinates_comp_id {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) : reindexCoordinates p m r ∘ₗ reindexCoordinates p m r' = LinearMap.id := by
  rw [reindexCoordinates_comp, show r ∘ r' = id from funext h, reindexCoordinates, Finsupp.lmapDomain_id]

theorem map_reindex_support_le {B : BlockSubmodule p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ coordinateSupport p m S) (h : ∀ l ∈ S, r l ∈ T) :
    B.map (reindexCoordinates p m r) ≤ coordinateSupport p m T :=
  (Submodule.map_mono hB).trans (map_coordinateSupport_le fun l hl => reindexCoordinates_basis r l ▸ basisVector_mem_support (h l hl))

theorem le_univ_support (B : BlockSubmodule p m) : B ≤ coordinateSupport p m Set.univ := fun _ _ => mem_coordinateSupport.2 fun _ h => absurd trivial h

theorem mem_inter_support {S T : Set ℕ} {v : BlockVector p m} : v ∈ coordinateSupport p m (S ∩ T) ↔ v ∈ coordinateSupport p m S ∧ v ∈ coordinateSupport p m T := by
  rw [coordinateSupport, Finsupp.supported_inter, Submodule.mem_inf]

def PreservesWeights (f : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (basisVector l) ∈ coordinateSupport p m {l' | w' l' = w l}

theorem reindex_preservesWeights {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : PreservesWeights (reindexCoordinates p m r) w w' :=
  fun l => reindexCoordinates_basis (p := p) (m := m) r l ▸ basisVector_mem_support (h l)

theorem PreservesWeights.sub {f g : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m} {w w' : ℕ → ℤ} (hf : PreservesWeights f w w') (hg : PreservesWeights g w w') :
    PreservesWeights (f - g) w w' := fun l => sub_mem (hf l) (hg l)

theorem PreservesWeights.smul {f : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m} {w w' : ℕ → ℤ} (hf : PreservesWeights f w w')
    (c : ZMod (p ^ (m + 1))) : PreservesWeights (c • f) w w' := fun l => Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} {ops : FrameOperations Ω} {X : WeightedFrame m Ω κ ops}

namespace WeightedFrame
variable (X) in
def RegularWeight (w : ℕ → ℤ) (B : BlockSubmodule p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ coordinateSupport p m {l | k l = w l} → X.RegularAt k B

namespace RegularWeight
variable {w w' : ℕ → ℤ} {B B' : BlockSubmodule p m} {f : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m}

theorem of_agree {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ coordinateSupport p m {l | k l = w l}) (h : X.RegularAt k B) : X.RegularWeight w B :=
  ⟨hB, fun _ e' => h.congr hB fun _ hv =>
    coordinateSupport_mono (fun _ hl => hl.1.trans hl.2.symm) (mem_inter_support.2 ⟨e hv, e' hv⟩)⟩

theorem of_regularAt {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.RegularAt k B) : X.RegularWeight k B :=
  of_agree hB (fun _ _ => mem_coordinateSupport.2 fun _ hl => absurd rfl hl) h

theorem regularAt {k : ℕ →₀ ℤ} (h : X.RegularWeight k B) : X.RegularAt k B := h.2 k fun _ _ => mem_coordinateSupport.2 fun _ hl => absurd rfl hl

theorem congr (h : X.RegularWeight w B) (e : B ≤ coordinateSupport p m {l | w l = w' l}) : X.RegularWeight w' B :=
  ⟨h.1, fun k e' => h.2 k fun _ hv =>
    coordinateSupport_mono (fun _ hl => hl.1.trans hl.2.symm) (mem_inter_support.2 ⟨e' hv, e hv⟩)⟩

theorem of_constant_weight (hB : B.FG) {c : ℤ} (e : B ≤ coordinateSupport p m {l | w l = c}) : X.RegularWeight w B :=
  ⟨hB, fun _ e' => .of_graded (.inl hB) <| gradedBy_of_le_weightSpace (c := c) fun _ hv =>
    coordinateSupport_mono (fun _ hl => hl.1.trans hl.2) (mem_inter_support.2 ⟨e' hv, e hv⟩)⟩

theorem bot : X.RegularWeight w ⊥ := of_constant_weight Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.RegularWeight w B) (h' : X.RegularWeight w' B) : X.RegularWeight (w + w') B := by
  obtain ⟨s, hs⟩ := finite_support_of_fg h.1
  obtain ⟨k, hk⟩ := exists_finite_weight s w
  obtain ⟨k', hk'⟩ := exists_finite_weight s w'
  refine of_agree h.1 (hs.trans (coordinateSupport_mono fun l hl => ?_))
    ((h.2 k (hs.trans (coordinateSupport_mono hk))).add (h'.2 k' (hs.trans (coordinateSupport_mono hk'))))
  exact congrArg₂ (· + ·) (hk l hl) (hk' l hl)

theorem inter_coordinateSupport (h : X.RegularWeight w B) (T : Set ℕ) : X.RegularWeight w (B ⊓ coordinateSupport p m T) := by
  classical
  obtain ⟨s, hs⟩ := finite_support_of_fg h.1
  obtain ⟨k, hk⟩ := exists_finite_weight s w
  have e : B ⊓ coordinateSupport p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ coordinateSupport p m T := by
    refine le_antisymm (fun v hv => ⟨hv.1, ?_⟩) (inf_le_inf_left _ (coordinateSupport_mono fun l hl => by simp [hl]))
    refine coordinateSupport_mono (fun l hl => ?_) (mem_inter_support.2 ⟨hs hv.1, hv.2⟩)
    by_contra hT
    exact hl.2 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hl.1, hT⟩))
  exact of_agree (fg_of_submodule h.1 inf_le_left) (inf_le_left.trans (hs.trans (coordinateSupport_mono hk)))
    (e ▸ (h.2 k (hs.trans (coordinateSupport_mono hk))).inter_off_coordinates h.1 _)

theorem map_disjoint_same_weight (h : X.RegularWeight w B) {s t : Finset ℕ} (hs : B ≤ coordinateSupport p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (basisVector l) ∈ coordinateSupport p m (t ∩ {l' | w l' = w l})) : X.RegularWeight w (B.map f) := by
  obtain ⟨k, hk⟩ := exists_finite_weight (s ∪ t) w
  have hsource : ∀ l ∈ s, k l = w l := fun l hl => hk l (Finset.mem_union_left _ hl)
  have htarget : ∀ l ∈ t, k l = w l := fun l hl => hk l (Finset.mem_union_right _ hl)
  refine of_agree (h.1.map f) ((Submodule.map_mono hs).trans (map_coordinateSupport_le fun l hl => ?_))
    (RegularAt.map_off_coordinates h.1 hs (fun l hl => ?_) (fun l hl => ?_) (h.2 k (hs.trans (coordinateSupport_mono hsource))))
  · exact coordinateSupport_mono (fun l' hl' => htarget l' hl'.1) (hf l hl)
  · exact coordinateSupport_mono (fun l' hl' => Finset.disjoint_right.1 d hl'.1) (hf l hl)
  · exact coordinateSupport_mono (fun l' hl' => (htarget l' hl'.1).trans (hl'.2.trans (hsource l hl).symm)) (hf l hl)

theorem map_disjoint_supports (h : X.RegularWeight w B) {s t : Finset ℕ} (hs : B ≤ coordinateSupport p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (basisVector l) ∈ coordinateSupport p m (t ∩ {l' | w' l' = w l})) : X.RegularWeight w' (B.map f) := by
  have h₁ : X.RegularWeight (fun l => if l ∈ s then w l else w' l) B :=
    h.congr (hs.trans (coordinateSupport_mono fun l (hl : l ∈ s) => (ite_eq_left hl).symm))
  have off : ∀ l ∈ t, (if l ∈ s then w l else w' l) = w' l := fun l hl => ite_eq_right (Finset.disjoint_right.1 d hl)
  refine (h₁.map_disjoint_same_weight hs d fun l hl => coordinateSupport_mono ?_ (hf l hl)).congr ?_
  · exact fun l' hl' => ⟨hl'.1, (off l' hl'.1).trans (hl'.2.trans (ite_eq_left hl).symm)⟩
  · exact (Submodule.map_mono hs).trans (map_coordinateSupport_le fun l hl => coordinateSupport_mono (fun l' hl' => off l' hl'.1) (hf l hl))

/-- First move B to new coordinates, then map down to the target. -/
theorem map (h : X.RegularWeight w B) (hf : PreservesWeights f w w') : X.RegularWeight w' (B.map f) := by
  obtain ⟨s, hs⟩ := finite_support_of_fg h.1
  set t := s.biUnion fun l => (f (basisVector l)).support
  set N := (s ∪ t).sup id + 1
  have lt : ∀ l ∈ s ∪ t, l < N := fun l hl => Nat.lt_succ_of_le (Finset.le_sup (f := id) hl)
  have d : ∀ u ⊆ s ∪ t, Disjoint u (s.image (· + N)) := fun u hu => Finset.disjoint_left.2 fun l hl hl' => by
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hl'
    exact absurd (lt _ (hu hl)) (by omega)
  have h₁ : X.RegularWeight (fun l => w (l - N)) (B.map (reindexCoordinates p m (· + N))) :=
    h.map_disjoint_supports hs (d s Finset.subset_union_left) fun l hl => reindexCoordinates_basis (p := p) (m := m) (· + N) l ▸
      basisVector_mem_support ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ : X.RegularWeight w' ((B.map (reindexCoordinates p m (· + N))).map (f ∘ₗ reindexCoordinates p m (· - N))) := by
    refine h₁.map_disjoint_supports (s := s.image (· + N)) (map_reindex_support_le hs fun l hl => Finset.mem_image_of_mem (· + N) hl)
      (d t Finset.subset_union_right).symm fun l hl => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl
    rw [LinearMap.comp_apply, reindexCoordinates_basis, Nat.add_sub_cancel]
    exact mem_inter_support.2 ⟨(Finsupp.mem_supported _ _).2
      (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (fun l => (f (basisVector l)).support) ha)), hf a⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc, reindexCoordinates_comp_id (fun l => Nat.add_sub_cancel l N),
    LinearMap.comp_id] at h₂

theorem sup_disjoint (h : X.RegularWeight w B) (h' : X.RegularWeight w B') (d : Disjoint B B') : X.RegularWeight w (B ⊔ B') :=
  ⟨h.1.sup h'.1, fun k e => RegularAt.sup_disjoint (.inl h.1) (.inl h'.1) d (h.2 k (le_sup_left.trans e))
    (h'.2 k (le_sup_right.trans e))⟩

theorem sup (h : X.RegularWeight w B) (h' : X.RegularWeight w B') : X.RegularWeight w (B ⊔ B') := by
  have e₀ : ∀ l, 2 * l / 2 = l := fun l => by omega
  have e₁ : ∀ l, (2 * l + 1) / 2 = l := fun l => by omega
  have h₀ : X.RegularWeight (fun l => w (l / 2)) (B.map (reindexCoordinates p m (2 * ·))) := h.map (reindex_preservesWeights fun l => by rw [e₀])
  have h₁ : X.RegularWeight (fun l => w (l / 2)) (B'.map (reindexCoordinates p m (2 * · + 1))) := h'.map (reindex_preservesWeights fun l => by rw [e₁])
  have d : Disjoint (B.map (reindexCoordinates p m (2 * ·))) (B'.map (reindexCoordinates p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported (s := {l | l % 2 = 0}) (t := {l | l % 2 = 1})
      (Set.disjoint_left.2 fun l (a : l % 2 = 0) (b : l % 2 = 1) => by omega)).mono
      (map_reindex_support_le (le_univ_support B) fun l _ => show 2 * l % 2 = 0 by omega)
      (map_reindex_support_le (le_univ_support B') fun l _ => show (2 * l + 1) % 2 = 1 by omega)
  have key := (h₀.sup_disjoint h₁ d).map (w' := w) (reindex_preservesWeights (r := (· / 2)) fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, reindexCoordinates_comp_id e₀, reindexCoordinates_comp_id e₁,
    Submodule.map_id, Submodule.map_id] at key

theorem finite_support (s : Finset ℕ) : X.RegularWeight w (coordinateSupport p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [coordinateSupport] using bot
  | insert a s _ ih =>
    have e : coordinateSupport p m (insert a s : Finset ℕ) = vectorSpan (basisVector a) ⊔ coordinateSupport p m s := by
      rw [coordinateSupport, coordinateSupport, Finset.coe_insert, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
        Set.image_insert_eq, Submodule.span_insert]
    rw [e]
    exact (of_constant_weight (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (basisVector_mem_support rfl))).sup ih
end RegularWeight
end WeightedFrame
end LinearSystems.Coordinates.GaussianGrid
end RationalAbcReading.LocalGeometry
end
