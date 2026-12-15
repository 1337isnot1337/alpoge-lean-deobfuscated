/- Reading edition
Studies coordinate forms obtained from columns of finitary linear group elements, proving
nondegeneracy and independence, and builds additive, scaling-compatible signed coordinate
sums lying in a fixed polar cone.
-/

module

public import P.PrimeCoordinates.E.EvenOddCoordinateShears
public import P.PrimeCoordinates.O.OppositeRepresentativesOfConeFunctionals

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : LinearGroup p j} {d : ℕ} {β β' : ℕ →₀ ℝ}

theorem twice_last_radius_le_twice_total (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

abbrev left_supplement_of_base (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (l : ℕ) : SampleDomain → ZMod (p ^ (j + 1)) := tripleForm _ ι (survives g l)

theorem nondegenerate_coord_forms_of_embedding (ι : ℕ ↪ ℕ) (g : LinearGroup p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    Uniform2 fun ω α => left_supplement_of_base ι g (i α) ω := by
  have := (nondegenerate_coord_family (twice_last_radius_le_twice_total p j) (i.trans ι)).rename2 (rho2 _ ι g)
  simp only [← rename_rho_coord (twice_last_radius_le_twice_total p j)]
  exact this
theorem nondegenerate_coord_forms_finset (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (s : Finset ℕ) : Uniform2 fun ω (l : s) => left_supplement_of_base ι g l ω :=
  nondegenerate_coord_forms_of_embedding ι g (Function.Embedding.subtype _)
theorem nondegenerate_coord_form (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (l : ℕ) : Uniform2 (left_supplement_of_base ι g l) :=
  (nondegenerate_family_iff.1 (nondegenerate_coord_forms_finset ι g {l})).1 ⟨l, Finset.mem_singleton_self l⟩
theorem coord_expansion_is_form (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (l : ℕ) : (coordinateExpansion ι g l).Is (left_supplement_of_base ι g l) := by
  rw [SignedDigitExpansion.Is, left_supplement_of_base, ← rename_rho_coord (twice_last_radius_le_twice_total p j), ker_rename, singleton_copySupport_is_coord (twice_last_radius_le_twice_total p j)]
  rfl
theorem rename_coord_form_mul (g' : LinearGroup p j) (l : ℕ) : rename2 (rho2 _ ι g') (left_supplement_of_base ι g l) = left_supplement_of_base ι (g' * g) l :=
  rho_apply_linear_form ι (twice_last_radius_le_twice_total p j) g' _
theorem indep_coord_forms_of_disjoint (ι : ℕ ↪ ℕ) (g : LinearGroup p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) => left_supplement_of_base ι g l ω) fun ω (l : t) => left_supplement_of_base ι g l ω := by
  have dep : ∀ s : Finset ℕ, DependsOn (fun ω (l : s) => coord2 (p ^ (j + 1)) (ι l) ω)
      ((s.image fun l => digitIndex (p ^ (j + 1)) (ι l) : Finset CoordSlot) : Set CoordSlot) := fun s _ _ e =>
    funext fun l => coord_dependsOn_of_mem (Finset.mem_image_of_mem (fun l => digitIndex _ (ι l)) l.2) e
  have := (indep_of_disjoint_supports (dep s) (dep t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (digitIndex_injective_iff.1 e)).2 h)).rename2 (rho2 _ ι g)
  simp only [← rename_rho_coord (twice_last_radius_le_twice_total p j)]
  exact this

theorem rho_smul_eq_of_supported_avoiding {I : Finset CoordSlot} {z : W.M.F} (h : SupportedOn I z) (hI : ∀ l, digitIndex (p ^ (j + 1)) (ι l) ∉ I)
    (g : LinearGroup p j) : rho2 _ ι g • z = z :=
  let ⟨d, hd⟩ := (finitaryLinearGroup.eventually_supportedOn g).exists
  h _ _ (rho_renaming_of_supportedOn ι (twice_last_radius_le_twice_total p j) hd) (disjoint_initialCoordSet_of_avoids hI d)
theorem supportedOn_initial_of_adapted (hg : finitaryLinearGroup.Support2 g d) {l : ℕ} (hl : l < d) {z : W.M.F} (h : (coordinateExpansion ι g l).On2 z) :
    SupportedOn (initialCoordSet (p ^ (j + 1)) ι d) z := by
  have := (SupportedOn.mono h (Finset.singleton_subset_iff.2 (mem_initialCoordSet_iff.2 ⟨l, hl, rfl⟩))).renaming
    (rho_renaming_of_supportedOn ι (twice_last_radius_le_twice_total p j) hg)
  exact smul_inv_smul (rho2 _ ι g) z ▸ this

def IsFiberStable (W : ResidueClosureModel p) (ι : ℕ ↪ ℕ) (g : LinearGroup p j) : Set W.M.F :=
  {z | ∀ l, MetricCone.Orthogonal2 ((coordinateExpansion ι g l).top W) ((coordinateExpansion ι g l).neg2 W) z}
theorem fixedPolar_isCone : TangentRealization (IsFiberStable W ι g) :=
  ⟨fun _ => compatible_zero _ _, fun c _ h l => (h l).smul c, fun _ hx _ hy l => (hx l).box (SignedDigitExpansion.of_equiv2 _) (hy l)⟩

theorem smul_partition_index_of_renaming {a : RenamingGroup} {I : Finset CoordSlot} (h : Renaming a.1 I) :
    a • partitionValue W (restrictTo I) = partitionValue W (restrictTo I) ∧ a • indexElement W I = indexElement W I :=
  ⟨(SignedDigitExpansion.partition_element_eq ⟨a, I⟩).symm.trans (congrArg (fun Y => W.F (PartitionPath.F Y)) h.move_coordinate_relations.1),
    (SignedDigitExpansion.neg_eq_of_agreeOff_eq (B := ⟨a, I⟩) (B' := SignedDigitExpansion.copySupport I) h.move_coordinate_relations.2).trans (one_smul _ _)⟩
theorem smul_principal_comm (a : RenamingGroup) (n n' : W.M.F) (b : ℝ) : a • level2 n n' b = level2 (a • n) (a • n') b := by
  rw [level2, smul_box2, smul_comm, smul_comm a, level2]
theorem rho_smul_signedCoordinateSum (g' : LinearGroup p j) : rho2 _ ι g' • signedCoordinateSum W ι g β = signedCoordinateSum W ι (g' * g) β := by
  rw [signedCoordinateSum, smul_finset_box_sum]
  refine finsetBoxSum_congr fun l _ => ?_
  rw [smul_principal_comm, ← (SignedDigitExpansion.move_top_neg _ _).1, ← (SignedDigitExpansion.move_top_neg _ _).2, coordinateExpansion, coordinateExpansion, map_mul]
  rfl
theorem supportedOn_signedCoordinateSum (hg : finitaryLinearGroup.Support2 g d) (hβ : β.support ⊆ Finset.range d) :
    SupportedOn (initialCoordSet (p ^ (j + 1)) ι d) (signedCoordinateSum W ι g β) :=
  have cone := (supported_on_closed_subcone (X := W.M.F) (initialCoordSet (p ^ (j + 1)) ι d)).1
  cone.coneSum fun _ hl => have hl' := Finset.mem_range.1 (hβ hl)
    cone.box _ (cone.smul _ _ (supportedOn_initial_of_adapted hg hl' (SignedDigitExpansion.on_top _).1)) _
      (cone.smul _ _ (supportedOn_initial_of_adapted hg hl' (SignedDigitExpansion.on_top _).2))
theorem exists_renaming_even_to_odd (W : ResidueClosureModel p) (j d : ℕ) : ∃ τ : RenamingGroup, ∀ (g : LinearGroup p j) (β : ℕ →₀ ℝ), finitaryLinearGroup.Support2 g d →
    β.support ⊆ Finset.range d → τ • signedCoordinateSum W evenEmbedding g β = signedCoordinateSum W oddEmbedding g β := by
  obtain ⟨τ, comm, move⟩ := exists_renaming_swapping_even_odd (twice_last_radius_le_twice_total p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  rw [signedCoordinateSum, smul_finset_box_sum]
  refine finsetBoxSum_congr fun l hl => ?_
  obtain ⟨e, e'⟩ := move l (Finset.mem_range.1 (hβ hl))
  have var : ((coordinateExpansion evenEmbedding g l).move τ).coord3 = (coordinateExpansion oddEmbedding g l).coord3 := by
    rw [SignedDigitExpansion.coord3, SignedDigitExpansion.move, coordinateExpansion, comm g hg, Subgroup.coe_mul, CoordIndex.move_mul, e]; rfl
  have cast_val_of_dvd : ((coordinateExpansion evenEmbedding g l).move τ).cast_val_of_dvd = (coordinateExpansion oddEmbedding g l).cast_val_of_dvd := by
    rw [SignedDigitExpansion.cast_val_of_dvd, SignedDigitExpansion.move, coordinateExpansion, comm g hg, Subgroup.coe_mul, CoordIndex.move_mul, e']; rfl
  rw [smul_principal_comm, ← (SignedDigitExpansion.move_top_neg _ _).1, ← (SignedDigitExpansion.move_top_neg _ _).2, SignedDigitExpansion.neg_eq_of_agreeOff_eq cast_val_of_dvd, SignedDigitExpansion.top, var, ← SignedDigitExpansion.top]

variable [W.IsDense]
theorem mem_polar_of_supported_inv_smul {I : Finset CoordSlot} {z : W.M.F} (h : SupportedOn I ((rho2 _ ι g)⁻¹ • z))
    (hI : ∀ l, digitIndex (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {digitIndex (p ^ (j + 1)) (ι l)}) : z ∈ IsFiberStable W ι g := fun l =>
  ((SignedDigitExpansion.of_equiv2 _).compatible_iff_inner_add_eq_zero z).1 ((hI l).elim
    (fun hl => SignedDigitExpansion.cancelsOnSteps_of_adapted (h.agreeOff (Finset.disjoint_singleton_left.2 hl))) fun hl => SignedDigitExpansion.cancelsOnSteps_of_on (h.mono hl))
theorem mem_polar_of_on_coord_expansion {m : ℕ} {z : W.M.F} (h : (coordinateExpansion ι g m).On2 z) : z ∈ IsFiberStable W ι g :=
  mem_polar_of_supported_inv_smul h fun l => (eq_or_ne l m).elim (fun e => .inr (e ▸ subset_rfl))
    fun hl => .inl fun e => hl (ι.injective (digitIndex_injective_iff.1 (Finset.mem_singleton.1 e)))
theorem mem_polar_of_fixedByStabilizer {m : ℕ} {z : W.M.F} (h : Invariant2 (left_supplement_of_base ι g m) z) : z ∈ IsFiberStable W ι g :=
  mem_polar_of_on_coord_expansion (h.on (coord_expansion_is_form ι g m).ge)
theorem mem_polar_of_supported_avoiding {I : Finset CoordSlot} {z : W.M.F} (h : SupportedOn I z) (hI : ∀ l, digitIndex (p ^ (j + 1)) (ι l) ∉ I)
    (g : LinearGroup p j) : z ∈ IsFiberStable W ι g :=
  mem_polar_of_supported_inv_smul (I := I) (by rwa [← map_inv, rho_smul_eq_of_supported_avoiding h hI]) fun l => .inl (hI l)

theorem represents_principal_on_polar (l : ℕ) (b : ℝ) : RepresentsWithOpposite (IsFiberStable W ι g) (level2 ((coordinateExpansion ι g l).top W) ((coordinateExpansion ι g l).neg2 W) b)
    fun z => b * pairing2 z ((coordinateExpansion ι g l).top W) :=
  RepresentsWithOpposite.level2 fixedPolar_isCone (mem_polar_of_on_coord_expansion (SignedDigitExpansion.on_top _).1) (mem_polar_of_on_coord_expansion (SignedDigitExpansion.on_top _).2) (fun _ hz => hz l) b
theorem represents_signedCoordinateSum (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (β : ℕ →₀ ℝ) : RepresentsWithOpposite (IsFiberStable W ι g) (signedCoordinateSum W ι g β)
    fun z => β.sum fun l b => b * pairing2 z ((coordinateExpansion ι g l).top W) :=
  RepresentsWithOpposite.coneSum fixedPolar_isCone fun l _ => represents_principal_on_polar l (β l)

omit [W.IsDense] in
theorem signedCoordinateSum_zero : signedCoordinateSum W ι g 0 = 0 := finsetBoxSum_empty _
theorem signedCoordinateSum_add : signedCoordinateSum W ι g (β + β') = signedCoordinateSum W ι g β ⊞₂ signedCoordinateSum W ι g β' :=
  (represents_signedCoordinateSum ι g _).unique2 ((represents_signedCoordinateSum ι g β).box fixedPolar_isCone (represents_signedCoordinateSum ι g β')) fun _ _ =>
    Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
theorem signedCoordinateSum_smul (c : ℝ≥0) : signedCoordinateSum W ι g ((c : ℝ) • β) = c • signedCoordinateSum W ι g β :=
  (represents_signedCoordinateSum ι g _).unique2 ((represents_signedCoordinateSum ι g β).smul fixedPolar_isCone c) fun _ _ => by
    rw [Finsupp.sum_smul_index' fun _ => zero_mul _, Finsupp.mul_sum]
    simp only [smul_eq_mul, mul_assoc]
theorem signedCoordinateSum_single (l : ℕ) (b : ℝ) :
    signedCoordinateSum W ι g (Finsupp.single l b) = level2 ((coordinateExpansion ι g l).top W) ((coordinateExpansion ι g l).neg2 W) b :=
  (represents_signedCoordinateSum ι g _).unique2 (represents_principal_on_polar l b) fun _ _ => Finsupp.sum_single_index (zero_mul _)
theorem signedCoordinateSum_single_nonneg (l : ℕ) (c : ℝ≥0) : signedCoordinateSum W ι g (Finsupp.single l c) = c • partitionValue W (left_supplement_of_base ι g l) := by
  rw [signedCoordinateSum_single, level2, Real.toNNReal_coe, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg), MetricCone.zero_smul2,
    box_zero, (coord_expansion_is_form ι g l).top]

theorem signedCoordinateSum_indicator_image (s : Finset ℕ) :
    signedCoordinateSum W ι g (∑ l ∈ s, Finsupp.single l 1) = rho2 _ ι g • partitionValue W (restrictTo (s.image fun l => digitIndex (p ^ (j + 1)) (ι l))) ∧
    signedCoordinateSum W ι g (∑ l ∈ s, Finsupp.single l (-1)) = rho2 _ ι g • indexElement W (s.image fun l => digitIndex (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have top : partitionValue W (restrictTo ∅) = 0 :=
      (partitionElement_eq_of_refines (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (partitionElement_const ())
    have neg : indexElement W ∅ = 0 := by simpa [Filtration2.IsOpposite, top] using partition_index_opposite (W := W) ∅
    simp [signedCoordinateSum_zero, top, neg, action_zero]
  | insert a s ha ih =>
    have hd : Disjoint {digitIndex (p ^ (j + 1)) (ι a)} (s.image fun l => digitIndex (p ^ (j + 1)) (ι l)) := by
      simpa [digitIndex_injective_iff] using ha
    rw [Finset.sum_insert ha, Finset.sum_insert ha, signedCoordinateSum_add, signedCoordinateSum_add, ih.1, ih.2, signedCoordinateSum_single, signedCoordinateSum_single,
      Finset.image_insert, Finset.insert_eq, partitionElement_disjoint_union hd, indexElement_disjoint_union hd, smul_box2, smul_box2, SignedDigitExpansion.partition_element_eq]
    simp [level2, coordinateExpansion, SignedDigitExpansion.neg2, Real.toNNReal_of_nonpos]
theorem signedCoordinateSum_range_of_supported (hg : finitaryLinearGroup.Support2 g d) :
    signedCoordinateSum W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) ι d)) ∧
    signedCoordinateSum W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = indexElement W (initialCoordSet (p ^ (j + 1)) ι d) :=
  have fixed := smul_partition_index_of_renaming (W := W) (rho_renaming_of_supportedOn ι (twice_last_radius_le_twice_total p j) hg)
  ⟨(signedCoordinateSum_indicator_image _).1.trans fixed.1, (signedCoordinateSum_indicator_image _).2.trans fixed.2⟩
theorem signedCoordinateSum_indicator_eq_partition (s : Finset ℕ) :
    signedCoordinateSum W ι g (∑ l ∈ s, Finsupp.single l 1) = partitionValue W fun ω (l : s) => left_supplement_of_base ι g l ω := by
  have names : partitionValue W (restrictTo (s.image fun l => digitIndex (p ^ (j + 1)) (ι l))) =
      partitionValue W fun ω (l : s) => coord2 (p ^ (j + 1)) (ι l) ω := by
    refine partitionElement_eq_of_refines (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l =>
      coord_dependsOn_of_mem (Finset.mem_image_of_mem (fun l => digitIndex _ (ι l)) l.2) fun n hn => congrFun e ⟨n, hn⟩
    obtain ⟨_, hn⟩ := n
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have target_matches : Setoid.ker (coord2 (p ^ (j + 1)) (ι l)) ω ω' := congrFun e ⟨l, hl⟩
    rw [singleton_copySupport_is_coord (twice_last_radius_le_twice_total p j)] at target_matches
    exact congrFun target_matches ⟨_, Finset.mem_singleton_self _⟩
  rw [(signedCoordinateSum_indicator_image s).1, names]
  simp only [← rename_rho_coord (twice_last_radius_le_twice_total p j)]
  exact smul_partitionElement _ (nondegenerate_coord_family (twice_last_radius_le_twice_total p j) ((Function.Embedding.subtype _).trans ι)).1

end AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
