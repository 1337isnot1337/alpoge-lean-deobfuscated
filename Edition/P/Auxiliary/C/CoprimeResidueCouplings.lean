/- Reading edition
Constructs uniform random residues whose reductions modulo pairwise coprime moduli depend
only on designated digit coordinates, and finds group elements whose stabilizers nearly
preserve given processes modulo each modulus.
-/

module

public import P.Auxiliary.J.JointBoxLawShiftAndResidues

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.Encoding2
open PrimeCoordinates (digitIndex coord2)

theorem nondegenerate_coords_of_embedding {π : Type} [Fintype π] [DecidableEq π] (q : π → ℕ) [∀ p, NeZero (q p)]
    (hq : ∀ p, 2 ≤ q p) (idx : π ↪ ℕ) : Uniform2 fun ω p => coord2 (q p) (idx p) ω := by
  have hlt : ∀ p (x : Fin (SizedIndex.size (digitIndex (q p) (idx p)))), (x : ℕ) < q p := fun p x => by
    have : (x : ℕ) < q p - 2 + 2 := x.isLt
    have := hq p
    omega
  let f : (∀ n : ↥(Finset.univ.image fun p => digitIndex (q p) (idx p)), Fin (SizedIndex.size n.1)) →
      ∀ p, ZMod (q p) := fun x p => (x ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩ : ℕ)
  have hf : f.Injective := fun x y h => funext fun ⟨n, hn⟩ => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hn
    have e := congrFun h p
    simp only [f, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt p _)] at e
    exact Fin.ext e
  refine (PrimeCoordinates.coordinate_restriction_nondegenerate _).comp (PrimeCoordinates.uniform_fibers_equiv (.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, ?_⟩)))
  simp only [Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_coe_sort]
  rw [Finset.prod_image (g := fun p => digitIndex (q p) (idx p))
    fun p _ p' _ h => idx.injective (congrArg Prod.snd h)]
  exact Finset.prod_congr rfl fun p _ => Nat.sub_add_cancel (hq p)
theorem map_val_eq_uniform {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {E : SampleDomain → ∀ α, ZMod (q α)} (h : Uniform2 E) :
    pairConsistencyIndicator.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun α => uniformMod (q α) := by
  have := fun α => isProbabilityMeasure_uniformMod (u := q α) (by exact_mod_cast NeZero.one_le)
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.pi_singleton, ENNReal.toReal_prod, ← measureReal_def,
    map_measureReal_apply (measurable_of_local l) MeasurableSet.of_discrete]
  simp only [← measureReal_def, uniformOn_real_singleton (Set.finite_Ico _ _), Set.ncard_Ico,
    Int.toNat_natCast, sub_zero]
  by_cases hBounds2 : ∀ α, c α ∈ Set.Ico (0 : ℤ) (q α)
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod (q α))} :=
      Set.ext fun ω => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, funext_iff]
        refine forall_congr' fun α => ⟨fun h' => ?_, fun h' => ?_⟩
        · simp [← h']
        · rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (hBounds2 α).1 (hBounds2 α).2]
    rw [e, ← prob, h.2]
    simp [hBounds2, Fintype.card_pi]
  · obtain ⟨α, hα⟩ := not_forall.1 hBounds2
    rw [Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα]), Set.preimage_eq_empty
      (Set.disjoint_singleton_left.2 fun ⟨ω, hω⟩ => hα (by
        rw [← hω]; exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩)),
      measureReal_empty]
variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (matrixBlock : σ → ι) (c : κ → ι) {Q : κ →
    ℕ}

theorem exists_local_crt_lift (hQ : ∀ b, 2 ≤ Q b) (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b'))
    (idx : κ × σ ↪ ℕ) :
    ∃ F : SampleDomain → σ → ℤ, Loc F ∧
      (pairConsistencyIndicator.map F = Measure.pi fun α => uniformMod (∏ b with c b = matrixBlock α, Q b : ℕ)) ∧
      ∀ b α, matrixBlock α = c b → ∀ ω ω' : SampleDomain, ω (digitIndex (Q b) (idx (b, α))) = ω' (digitIndex (Q b) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b] := by
  classical
  haveI : ∀ b, NeZero (Q b) := fun b => ⟨by linarith [hQ b]⟩
  let s α : Finset κ := Finset.univ.filter fun b => c b = matrixBlock α
  let e α : ZMod (∏ b ∈ s α, Q b) ≃+* ∀ i : s α, ZMod (Q i) :=
    (ZMod.ringEquivCongr (Finset.prod_coe_sort _ Q).symm).trans
      (ZMod.prodEquivPi (fun i : s α => Q i) fun i j hij => hc fun h => hij (Subtype.ext h))
  haveI : ∀ α, NeZero (∏ b ∈ s α, Q b) := fun _ =>
    ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let f : (∀ p : κ × σ, ZMod (Q p.1)) →+ ∀ α, ZMod (∏ b ∈ s α, Q b) :=
    { toFun x α := (e α).symm fun i => x (i.1, α)
      map_zero' := funext fun α => (e α).symm.map_zero
      map_add' x y := funext fun α => (e α).symm.map_add _ _ }
  have hG := (nondegenerate_coords_of_embedding (fun p => Q p.1) (fun p => hQ p.1) idx).comp (PrimeCoordinates.uniform_fibers_surjective_add_hom f
    fun z => ⟨fun p => if hp : c p.1 = matrixBlock p.2 then e p.2 (z p.2) ⟨p.1, by simp [s, hp]⟩ else 0,
      funext fun α => (e α).symm_apply_eq.2 (funext fun i => by
        simp [(Finset.mem_filter.1 i.2).2])⟩)
  refine ⟨_, hG.1.comp fun y α => ((y α).val : ℤ), map_val_eq_uniform hG, fun b α hb ω ω' hω => ?_⟩
  have hmem : b ∈ s α := by simp [s, hb]
  have key ω : (((f (fun p => coord2 (Q p.1) (idx p) ω) α).val : ℤ) : ZMod (Q b)) =
      coord2 (Q b) (idx (b, α)) ω := by
    have := RingHom.congr_fun (Subsingleton.elim ((Pi.evalRingHom (fun i : s α => ZMod (Q i))
      ⟨b, hmem⟩).comp (e α)) (ZMod.castHom (Finset.dvd_prod_of_mem Q hmem) (ZMod (Q b))))
    rw [Int.cast_natCast, ZMod.natCast_val]
    simpa [f] using (this (f (fun p => coord2 (Q p.1) (idx p) ω) α)).symm
  rw [← ZMod.intCast_eq_intCast_iff]
  exact (key ω).trans ((congrArg (fun v : Fin _ => ((v : ℕ) : ZMod (Q b))) hω).trans (key ω').symm)
theorem local_model_log_estimate {Z : σ → SampleDomain → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ g : finiteRenamingGroup, ∀ b α, matrixBlock α = c b → ∀ h : finiteRenamingGroup,
      (∀ ω, (g⁻¹ * h * g : finiteRenamingGroup).1 ω (digitIndex (Q b) (idx (b, α))) = ω (digitIndex (Q b) (idx (b, α)))) →
      pairConsistencyIndicator.real {ω | ¬ Z α ω ≡ rename2 h (Z α) ω [ZMOD Q b]} ≤
        2 * totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω % (∏ b with c b = matrixBlock α, Q b : ℕ))
          (Measure.pi fun α => uniformMod (∏ b with c b = matrixBlock α, Q b : ℕ)) := by
  classical
  obtain ⟨F, lF, hF, hres⟩ := exists_local_crt_lift matrixBlock c hQ hc idx
  have hLocMod : Loc fun ω α => Z α ω % (∏ b with c b = matrixBlock α, Q b : ℕ) :=
    (PrimeCoordinates.Loc.stack l).comp fun x α => x α % (∏ b with c b = matrixBlock α, Q b : ℕ)
  obtain ⟨g, hg⟩ := exists_renaming_coupling lF hLocMod
  rw [hF, total_variation_symm] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  let A ω := rename2 g F ω ≠ fun α => Z α ω % (∏ b with c b = matrixBlock α, Q b : ℕ)
  have hModEqOutsideA ω (hω : ¬ A ω) : Z α ω ≡ F (g.1.symm ω) α [ZMOD Q b] := by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    exact (Int.mod_modEq _ _).symm.of_dvd (Int.natCast_dvd_natCast.2
      (Finset.dvd_prod_of_mem Q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb.symm⟩)))
  have inv ω : F (g.1.symm (h.1.symm ω)) α ≡ F (g.1.symm ω) α [ZMOD Q b] :=
    hres b α hb _ _ (by simpa [Equiv.Perm.inv_def] using (hh (g.1.symm (h.1.symm ω))).symm)
  have e2 : prob (rename2 h A) = prob A := PrimeCoordinates.prob_rename h (((lF.rename2 g).pair2 hLocMod).comp fun p => p.1 ≠ p.2)
  calc pairConsistencyIndicator.real {ω | ¬ Z α ω ≡ rename2 h (Z α) ω [ZMOD Q b]}
    _ ≤ pairConsistencyIndicator.real ({ω | A ω} ∪ {ω | rename2 h A ω}) := measureReal_mono fun ω hω => by_contra fun hn =>
        hω ((hModEqOutsideA ω (not_or.1 hn).1).trans ((inv ω).symm.trans (hModEqOutsideA _ (not_or.1 hn).2).symm))
    _ ≤ prob A + prob (rename2 h A) := measureReal_union_le _ _
    _ ≤ _ := by rw [e2]; unfold prob; linarith
end AuxiliaryTheory.EffectiveMixedShimuraModelForm.Encoding2
