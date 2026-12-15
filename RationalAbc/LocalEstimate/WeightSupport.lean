import RationalAbc.LocalEstimate.WeightRestriction
import RationalAbc.LocalEstimate.WeightChanges

/-!
# Moving a graded image off a finite support

Archive P.M73641. If two weights agree on all coordinates supporting B,
their difference has weight zero there. This lets us remove finitely
many coordinates from B by projection or intersection without having
to change the weight. The two interpolation operations in WeightedFrame stay arbitrary throughout.

For a weight-preserving map f that sends the supporting coordinates of B
outside this finite set, first restrict the domain to that set. The
resulting φ squares to zero, so 1 + φ is a change of frame with inverse
1 − φ. Apply it to B, then delete the original support. What remains is
the image of B under f. Here hyperplane p m a uses the identity frame (the 1 in the archive).
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open Filter Finsupp
namespace LinearSystems.Coordinates.GaussianGrid
open BlockSubmodule
variable {p m : ℕ}

abbrev coordinateSupport (p m : ℕ) (S : Set ℕ) : BlockSubmodule p m := Finsupp.supported _ _ S

theorem mem_coordinateSupport {S : Set ℕ} {v : BlockVector p m} : v ∈ coordinateSupport p m S ↔ ∀ l, l ∉ S → v l = 0 := Finsupp.mem_supported' _ _

theorem basisVector_mem_support {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (basisVector l : BlockVector p m) ∈ coordinateSupport p m S :=
  Finsupp.single_mem_supported _ _ h

theorem coordinateSupport_mono {S T : Set ℕ} (h : S ⊆ T) : coordinateSupport p m S ≤ coordinateSupport p m T := Finsupp.supported_mono h

theorem map_coordinateSupport_le {S : Set ℕ} {f : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m} {N : BlockSubmodule p m}
    (h : ∀ l ∈ S, f (basisVector l) ∈ N) : (coordinateSupport p m S).map f ≤ N := by
  rw [coordinateSupport, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

theorem map_eq_of_agree {B : BlockSubmodule p m} {f g : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m} (h : ∀ v ∈ B, f v = g v) :
    B.map f = B.map g :=
  SetLike.coe_injective (Set.image_congr h)

theorem finite_support_of_fg {B : BlockSubmodule p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ coordinateSupport p m s := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v hv => ?_⟩
  exact (Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem Finsupp.support hv))

theorem exists_finite_weight (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def retainCoordinates (S : Set ℕ) [DecidablePred (· ∈ S)] : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem retainCoordinates_apply (S : Set ℕ) [DecidablePred (· ∈ S)] (v : BlockVector p m) (l : ℕ) :
    retainCoordinates S v l = if l ∈ S then v l else 0 := rfl

theorem retainCoordinates_eq_self {S : Set ℕ} [DecidablePred (· ∈ S)] {v : BlockVector p m} (h : v ∈ coordinateSupport p m S) : retainCoordinates S v = v := by
  ext l
  rw [retainCoordinates_apply]
  split_ifs with hl
  · rfl
  · exact (mem_coordinateSupport.1 h l hl).symm

theorem retainCoordinates_eq_zero {S : Set ℕ} [DecidablePred (· ∈ S)] {v : BlockVector p m} (h : v ∈ coordinateSupport p m Sᶜ) : retainCoordinates S v = 0 := by
  ext l
  rw [retainCoordinates_apply]
  split_ifs with hl
  · exact mem_coordinateSupport.1 h l (not_not.2 hl)
  · rfl

theorem eraseCoordinate_apply (a : ℕ) (v : BlockVector p m) (l : ℕ) : eraseCoordinate a v l = if l = a then 0 else v l := by
  by_cases h : l = a <;> simp [eraseCoordinate, h]

def squareZeroChange (φ : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m) (h2 : ∀ v, φ (φ v) = 0) (h0 : ∀ᶠ l in atTop, φ (basisVector l) = 0) :
    BlockFrame p m := by
  refine ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] }, ?_⟩
  exact h0.mono fun l hl => by
      change basisVector l + φ (basisVector l) = basisVector l
      rw [hl, add_zero]

theorem squareZeroChange_preserves_weights {φ : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (basisVector l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (basisVector l) ∈ weightSpace p m k (k l)) :
    CarriesWeights (squareZeroChange φ h2 h0) k k := by
  intro c
  have hφ : ∀ v ∈ weightSpace p m k c, φ v ∈ weightSpace p m k c := fun v hv =>
    map_coordinateSupport_le (S := {l | k l = c}) (fun l (hl : k l = c) => hl ▸ hk l) ⟨v, hv, rfl⟩
  refine le_antisymm ?_ fun v hv => ⟨v - φ v, sub_mem hv (hφ v hv), ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact add_mem hv (hφ v hv)
  · exact (squareZeroChange φ h2 h0).1.apply_symm_apply v

variable [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} {ops : FrameOperations Ω} {X : WeightedFrame m Ω κ ops}

theorem fg_of_submodule {N N' : BlockSubmodule p m} (h : N'.FG) (le : N ≤ N') : N.FG := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact h.of_le le

namespace WeightedFrame
namespace RegularAt
variable {k k' : ℕ →₀ ℤ} {B : BlockSubmodule p m}

theorem congr (hB : B.FG) (e : B ≤ coordinateSupport p m {l | k l = k' l}) (h : X.RegularAt k B) : X.RegularAt k' B := by
  have h0 : X.RegularAt (k' - k) B := of_graded (.inl hB) <| gradedBy_of_le_weightSpace (c := 0) <|
    e.trans <| coordinateSupport_mono fun l (hl : k l = k' l) => show (k' - k) l = 0 by simp [hl]
  simpa using h.add h0

theorem omit_coordinates (hB : B.FG) (h : X.RegularAt k B) (s : Finset ℕ) : X.RegularAt k (B.map (retainCoordinates (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    have : (retainCoordinates (↑(∅ : Finset ℕ))ᶜ : BlockVector p m →ₗ[_] _) = LinearMap.id := by
      refine LinearMap.ext fun v => Finsupp.ext fun l => ?_
      simp [retainCoordinates_apply]
    rwa [this, Submodule.map_id]
  | insert a s _ ih =>
    have e : (retainCoordinates (↑(insert a s))ᶜ : BlockVector p m →ₗ[_] _) = eraseCoordinate a ∘ₗ retainCoordinates (↑s)ᶜ := by
      refine LinearMap.ext fun v => Finsupp.ext fun l => ?_
      by_cases hl : l = a <;> simp [retainCoordinates_apply, eraseCoordinate_apply, hl]
    rw [e, Submodule.map_comp]
    refine (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_
    rintro _ ⟨v, -, rfl⟩
    refine mem_coordinateSupport.2 fun l hl => ?_
    by_cases hla : l = a
    · simp [eraseCoordinate_apply, hla]
    · exact absurd (Finsupp.erase_ne hla) hl

theorem inter_off_coordinates (hB : B.FG) (h : X.RegularAt k B) (s : Finset ℕ) : X.RegularAt k (B ⊓ coordinateSupport p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa [coordinateSupport] using h
  | insert a s _ ih =>
    have e : B ⊓ coordinateSupport p m (↑(insert a s))ᶜ = B ⊓ coordinateSupport p m (↑s)ᶜ ⊓ hyperplane p m a := by
      ext v
      simp only [Submodule.mem_inf, mem_coordinateSupport, mem_standardHyperplane, Set.mem_compl_iff, not_not, Finset.mem_coe,
        Finset.forall_mem_insert]
      tauto
    rw [e]
    refine (ih.inter_hyperplane (fg_of_submodule hB inf_le_left) a).congr (fg_of_submodule hB (inf_le_left.trans inf_le_left)) ?_
    rintro v ⟨-, hv⟩
    refine mem_coordinateSupport.2 fun l hl => ?_
    by_cases hla : l = a
    · exact hla ▸ mem_standardHyperplane.1 hv
    · exact absurd (Finsupp.erase_ne hla) hl

theorem map_off_coordinates (hB : B.FG) {s : Finset ℕ} (hs : B ≤ coordinateSupport p m s) {f : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m}
    (hf : ∀ l ∈ s, f (basisVector l) ∈ coordinateSupport p m (↑s)ᶜ) (hk : ∀ l ∈ s, f (basisVector l) ∈ weightSpace p m k (k l)) (h : X.RegularAt k B) :
    X.RegularAt k (B.map f) := by
  set φ : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m := f ∘ₗ retainCoordinates (↑s) with hφ
  have off : ∀ l, l ∉ s → φ (basisVector l) = 0 := fun l hl => by
    rw [hφ, LinearMap.comp_apply, retainCoordinates_eq_zero (basisVector_mem_support hl), map_zero]
  have on : ∀ v ∈ coordinateSupport p m s, φ v = f v := fun v hv => by rw [hφ, LinearMap.comp_apply, retainCoordinates_eq_self hv]
  have im : ∀ v, φ v ∈ coordinateSupport p m (↑s)ᶜ := fun v =>
    map_coordinateSupport_le hf ⟨retainCoordinates (↑s) v, mem_coordinateSupport.2 fun l hl => by rw [retainCoordinates_apply, ite_eq_right hl], rfl⟩
  have h2 : ∀ v, φ (φ v) = 0 := fun v => by
    rw [hφ, LinearMap.comp_apply, retainCoordinates_eq_zero (im v), map_zero]
  have h0 : ∀ᶠ l in atTop, φ (basisVector l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => off l fun hs => (Finset.le_sup (f := id) hs).not_gt hl
  have hk' : ∀ l, φ (basisVector l) ∈ weightSpace p m k (k l) := fun l => by
    by_cases hl : l ∈ s
    · exact on _ (basisVector_mem_support hl) ▸ hk l hl
    · exact off l hl ▸ zero_mem _
  have key : X.RegularAt k ((B.map (LinearMap.id + φ)).map (retainCoordinates (↑s)ᶜ)) :=
    (h.map (squareZeroChange_preserves_weights h2 h0 hk') (.inl hB)).omit_coordinates (hB.map _) s
  rw [← Submodule.map_comp] at key
  refine map_eq_of_agree (fun v hv => ?_) ▸ key
  change retainCoordinates (↑s)ᶜ (v + φ v) = f v
  rw [map_add, retainCoordinates_eq_self (im v), retainCoordinates_eq_zero (by simpa using hs hv), zero_add, on v (hs hv)]
end RegularAt
end WeightedFrame
end LinearSystems.Coordinates.GaussianGrid
end RationalAbcReading.LocalGeometry
end
