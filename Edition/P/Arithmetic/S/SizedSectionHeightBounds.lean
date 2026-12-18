/- Reading edition
Defines a section height bound variant with an algebraic size hypothesis, derives it from
a Vojta-style bound, and transfers it back to the original section height bound through a
lift.
-/

import P.Arithmetic.R.RegularFunctionAlgebra
import P.Arithmetic.L.LangVojtaExplicitInequalities
import P.Arithmetic.Z.ZeroCoordinateReplacement

namespace ArithmeticCore.EffectiveSectionBounds

open MvPolynomial NumberField Height Module StatementData V.Vojta HeightTransfer2

def SizedSectionHeightBound (G : ℕ → ℕ) : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : ImportedHeightTransferSite M) (q : X.K), Data2 g B e p → X.Size2 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → AlgOfSize2 g (X.x ∘ X.T) q → (∀ i, X.CoordinateDomination B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises2 X.x y →
    Exceptional2 (G g) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * count2 B e y + (k + 1) * logHeight y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem sizedSectionBound_of_vojta {G₀ G G' : ℕ → ℕ} (le : ∀ b, G₀ b ≤ G b) (hL : Lift G G') (additionLawsExistIff : Size2.BoxEstimates G)
    (periodBounds_simplify : ProofSteps.ImportedPairHeightWith G₀) : SizedSectionHeightBound G' := by
  intro g M r N m k B e p X q hd hX hm ne hq hs sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.le_growth_iterate i g
  have two : g + 2 ≤ G^[1] g := hG.add_two_le_growth g
  have hM := hd.1
  have hn := X.basis_card_le_coord_count
  let P := ZeroCoordinateReplacement.pair2 X.one X.top X.D (fun j => (hd.2.1 j).1) ne
  have comp : ∀ (R : Type) [One R] (w : Fin (M + 1) → R), ZeroCoordinateReplacement.replaceZeroCoords X.x w ∘ X.T = w ∘ X.T := fun R _ w =>
    funext fun i => ZeroCoordinateReplacement.fill_eq_self_of_ne_zero w (X.transcendence_coord_ne_zero i)
  have size : ∀ b, AlgOfSize2 g (X.x ∘ X.T) (ZeroCoordinateReplacement.replaceZeroCoords X.x X.x b) := fun b => by
    obtain ⟨c, -, hc⟩ := ZeroCoordinateReplacement.exists_nonzero_coord_eq_fill X.one b
    rw [hc _ _ X.one]
    exact hX c
  have hLift : ∀ {s}, Bounded2 g s → Bounded2 (G^[5] g) (ZeroCoordinateReplacement.zeroCoordSubstitution X.x s) := fun h =>
    bounded_mono141 (hG.up (hG.val_add_le (up 0) (by simp)) (by norm_num)) (ZeroCoordinateReplacement.bounded_zero_coord_substitution h)
  have quot : ∀ i, QuotOfSize2 (G^[5] g) (ZeroCoordinateReplacement.replaceZeroCoords X.x X.x) (aeval X.x (p i) * q / X.determinantValue (X.x ∘ X.T) ^ m) := by
    intro i
    have h₄ : AlgOfSize2 (G (G^[3] g)) X.independentParameterField4.y (aeval X.x (p i) * q / X.determinantValue (X.x ∘ X.T) ^ m) := by
      refine (additionLawsExistIff.2.1 X.independentParameterField4 _ (Option (Fin (M + 1)))).1 (fun o => o.elim q X.x) _ ?_
        ⟨rename some (p i) * MvPolynomial.X none * (∏ c, MvPolynomial.X (some (X.T c))) ^ m, 1, ?_, bounded_one,
          by simp, ?_⟩
      · rintro (_ | b)
        exacts [alg_of_size_mono2 (up 3) hs, alg_of_size_mono2 (up 3) (hX b)]
      · refine bounded_mono141 ?_ (bounded_mul36 (bounded_mul36 (bounded_rename34 (hd.2.2 i) _) (bounded_variable2 _)) (bounded_pow
          ((polynomial_bound_properties2 _ _ 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun c _ => bounded_variable2 _).2 m))
        refine hG.val_add_le (hG.up (le_trans (by omega) two) (by norm_num)) (hG.val_prod_le_add (le_trans (by omega) two) ?_)
        simpa using le_trans (show X.n ≤ g + 2 by omega) two
      · rw [X.volume_coords_eq_inv_prod]
        simp [aeval_rename, Function.comp_def]
    have h₅ : G (G (G^[3] g)) = G^[5] g := by simp only [Function.iterate_succ_apply']
    have hGStep : g + 2 ≤ G (G^[3] g) := (hG.up two (by norm_num)).trans (hG.lowerTail _).le
    rw [← h₅]
    exact additionLawsExistIff.2.2.2.2.1 X.independentParameterField4 _ _ _ _ ⟨(Fintype.card_fin _).trans_le (le_trans (by omega) hGStep),
      (Fintype.card_fin _).trans_le (le_trans (by omega) hGStep),
      fun b => alg_of_size_mono2 (le_trans (by omega) hGStep) (size b)⟩
      h₄ (P.coordinatesGenerateField.ge trivial)
  have h₀ := ZeroCoordinateReplacement.specialises_coord_eq_zero hy
  have h₁ := ZeroCoordinateReplacement.specialises_first_coord_eq_one hy X.one
  have key := periodBounds_simplify (G^[5] g) P X.T m k N (fun i => aeval X.x (p i) * q) (fun i => ZeroCoordinateReplacement.zeroCoordSubstitution X.x (p i)) q⁻¹
    ⟨⟨le_trans (show M + r ≤ g by omega) (up 5), by rw [show P.x ∘ X.T = _ from comp _ _]; exact X.basis.1,
      fun b => by rw [show P.x ∘ X.T = _ from comp _ _]; exact alg_of_size_mono2 (up 5) (size b),
      fun j => hLift (hd.2.1 j).2⟩, hG.up (hG.val_add_le (i := 0) hm (show N ≤ g by omega)) (by norm_num),
      fun i => by rw [show P.x ∘ X.T = _ from comp _ _]; exact quot i⟩
    (fun i O b hO hb => by
      obtain ⟨c, hc, e₁, e₂, e₃⟩ := ZeroCoordinateReplacement.chart2 X.one O b hb
      obtain ⟨u, u₁, hu2, u₃⟩ := sec i O c hO hc e₂
      exact ⟨u, u₁, by rwa [← e₁] at hu2, fun ⟨j, hj⟩ => u₃ ⟨j, by rwa [← e₃]⟩⟩)
    (fun i => hLift (hd.2.2 i)) (fun i => by
      rw [show aeval P.x (ZeroCoordinateReplacement.zeroCoordSubstitution X.x (p i)) = _ from ZeroCoordinateReplacement.aeval_fill_zeroed (fun _ h => h) _]
      field_simp)
    F (ZeroCoordinateReplacement.replaceZeroCoords X.x y) (ZeroCoordinateReplacement.chartGenerators_specialise_at_point hy)
  set d := finrank ℚ F
  have hb : G₀ (G^[5] g + d) ≤ G^[7] (g + d) := (le _).trans (hG.growth_le_step (hG.val_add_le
    (hG.iterate_growth_le_tower le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_growth_iterate 5 _))))
  refine key.imp (fun h => exceptional_mono (hL.le ((le _).trans (hG.growth_le_step (i := 5) le_rfl)) (by norm_num))
    (by rwa [comp] at h)) fun h => ?_
  have hc : P.truncCount2 (ZeroCoordinateReplacement.replaceZeroCoords X.x y) = count2 B e y / d := by
    simp only [Pair.truncCount2, count2, P, ZeroCoordinateReplacement.aeval_fill_zeroed h₀, ZeroCoordinateReplacement.exists_lt_valuation_fill_pow_iff _ X.one h₀ h₁]
    rfl
  simp only [ZeroCoordinateReplacement.aeval_fill_zeroed h₀] at h
  rw [hc, ZeroCoordinateReplacement.log_height_fill_eq h₀ h₁] at h
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hb' : (d * G₀ (G^[5] g + d) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast hL.le (hG.val_prod_le_add ((Nat.le_add_left _ _).trans (hG.le_growth_iterate 7 _)) hb) (by norm_num)
  have hε : (1 / ((G^[5] g : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have := mul_le_mul_of_nonneg_right hε (logHeight_nonneg y)
  have := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (one_le_one_add_log_abs_discr4 F))
  rw [div_le_iff₀ hd₀] at h
  refine h.trans (le_trans (le_of_eq ?_) (show m * count2 B e y + (k + 1 / ((G^[5] g : ℕ) + 1)) * logHeight y +
    d * G₀ (G^[5] g + d) * (1 + Real.log |(discr F : ℝ)|) ≤ _ by linarith))
  field_simp

theorem sectionHeightBound_of_sized {G G' : ℕ → ℕ} (hL : Lift G G') (periodBounds_simplify : SizedSectionHeightBound G) (small : PowerSectionExists G) :
    SectionHeightBound G' := by
  intro g M r N m k B e p X q hd hX hm ne hq sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.le_growth_iterate i g
  have two : g + 2 ≤ G^[1] g := hG.add_two_le_growth g
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * (g + 1) := ⟨_, rfl⟩
  have j₂ : j ≤ G^[2] g := hj ▸ hG.val_prod_le_add (le_trans (by omega) two) (le_trans (by omega) two)
  have hjG : j * g ≤ G^[3] g := hG.val_prod_le_add j₂ (up 2)
  have hw : m * j + k * j ≤ G^[3] g := le_trans (by nlinarith) hjG
  have hd' := hd.pow j (up 3) hjG
  obtain ⟨L, q', L₀, L₁, hq', hs, hSmall⟩ := small (G^[3] g) M r N (m * j) (k * j) B e _ X (q ^ j) hd' (hX.mono (up 3))
    hw ne (pow_ne_zero j hq) fun i => by simpa only [map_pow, mul_pow] using (sec i).pow j
  have four : G (G^[3] g) ≤ G^[4] g := hG.growth_le_step le_rfl
  have L₄ := L₁.trans four
  have succ : G^[3] g + 1 ≤ G^[4] g := (hG.lowerTail _).trans_le four
  have key := periodBounds_simplify (G^[5] g) M r N _ _ B e _ X q' (hd'.pow L (hG.up le_rfl (by norm_num))
    (hG.val_prod_le_add L₄ (hG.up le_rfl (by norm_num)))) (hX.mono (up 5))
    (show m * j * L + (k * j + 1) * L ≤ _ from le_trans (by nlinarith) (hG.val_prod_le_add succ L₄)) ne hq'
    (alg_of_size_mono2 (hG.up four (by norm_num)) hs) (fun i => by simpa only [map_pow] using hSmall i) F y hy
  set d := finrank ℚ F
  have hb : G (G^[5] g + d) ≤ G' (g + d) := hL.le (hG.growth_le_step (hG.val_add_le
    (hG.iterate_growth_le_tower le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_growth_iterate 5 _)))) (by norm_num)
  refine key.imp (exceptional_mono (hL.le (hG.growth_le_step (i := 5) le_rfl) (by norm_num))) fun h => ?_
  rw [logHeight_eval_pow, logHeight_eval_pow] at h
  have hL₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 L₀
  have hj₁ : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
  have hjEq : (j : ℝ) * (1 / (g + 1)) = 2 := by
    rw [hj]
    push_cast
    field_simp
  have hb' : (G (G^[5] g + d) : ℝ) ≤ L * (j * G' (g + d)) := (Nat.cast_le.2 hb).trans
    ((le_mul_of_one_le_left (by positivity) hj₁).trans (le_mul_of_one_le_left (by positivity) hL₁))
  have hc := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (one_le_one_add_log_abs_discr4 F))
  have ht := mul_le_mul_of_nonneg_right hL₁ (logHeight_nonneg y)
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (h.trans ?_) (one_pos.trans_le hL₁)) (one_pos.trans_le hj₁)
  have : (L : ℝ) * (j * ((k + 1 / (g + 1)) * logHeight y)) = (k * j + 2) * L * logHeight y := by
    rw [← hjEq]
    ring
  push_cast
  nlinarith

end ArithmeticCore.EffectiveSectionBounds
