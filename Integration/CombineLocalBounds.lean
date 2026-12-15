import RationalAbc.LocalEstimate.Normalization
import P.M57609
import P.M60705

/-!
# Combining the two relative length bounds

The same height F and scale σ control the upper and lower
relative length errors. To use the two bounds, first transport words
and polynomials to the representatives modulo pⁿ. The lower comparison
also needs division by a polynomial nonzero at the selected point.

The final theorem takes nine inputs. See project 11, P.M77216.
-/

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace RationalAbcReading.Original

open w439130 w439130.w873140
open w357961
open w357961.w560388 (w689164)
open w357961.w560388.w846893 (ev)
open w357961.w560388 renaming w689164 → Word, w816080 → Parameters
open w357961.w560388.w779380 renaming w646443 → ResidueField, w478944 → BoxParameters,
  w704127 → CoordinateData, w957165 → level, w756867 → leafCount, w935253 → leafCount_map
open w357961.w560388.w846893 renaming v973332 → WittCoordIdx, w664217 → integerPoint,
  w271546 → weightAtMost, w240864 → truncatedSpace, w084218 → vanishingSpace,
  w606670 → mem_weightAtMost, w516864 → mem_truncatedSpace, w230301 → mem_aboveWeight
open w439130 renaming w667447 → Constraint
open w439130.w873140 renaming w213154 → thresholdJoin, w300223 → shrinkConstraint,
  w451021 → polynomialConstraint, v732368 → admissible, v868193 → ExtendedPoint,
  w185648 → originalAtom, w337679 → FinalComparisonInput, v394629 → boxParameters,
  w725681 → LocalData, w991617 → SizeHypotheses,
  w885786 → auxiliaryHeight, w879222 → logRadius

-- Project 11 · P.M77216 · lines 13–27
-- Passing from a closed weight bound to a strict one requires slack.
-- The vanishing condition goes in the opposite direction.
section Spaces
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem closedWeight_le_open {ω : ι → ℝ} {γ γ' : ℝ} (h : γ < γ') :
    weightAtMost p dep (ResidueField p) ω γ ≤ truncatedSpace p dep (ResidueField p) ω γ' :=
  fun _ hQ => mem_truncatedSpace.2 fun a ha => lt_of_le_of_lt (mem_weightAtMost.1 hQ a ha) h

private theorem openWeight_mono {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    truncatedSpace p dep (ResidueField p) ω γ ≤ truncatedSpace p dep (ResidueField p) ω γ' :=
  fun _ hQ => mem_truncatedSpace.2 fun a ha => lt_of_lt_of_le (mem_truncatedSpace.1 hQ a ha) h

private theorem vanishing_antitone {y : w560388.w846893.w300491 p ι (ResidueField p)} {ω : ι → ℝ} {θ θ' : ℝ}
    (h : θ' ≤ θ) :
    vanishingSpace dep (ResidueField p) y ω θ ≤ vanishingSpace dep (ResidueField p) y ω θ' :=
  fun _ hQ => mem_aboveWeight.2 fun a ha => lt_of_le_of_lt h (mem_aboveWeight.1 hQ a ha)

-- Project 11 · P.M77216 · lines 29–40
-- Reducing each integer modulo pⁿ leaves evaluation unchanged when
-- the depths are at most n. Every word lies in the final truncation.
private theorem evaluation_mod_prime_power {n : ℕ} (hdepth : ∀ l, dep l ≤ n) (z : ι → ℤ) :
    ev (ResidueField p) dep (integerPoint p (ResidueField p) fun l => (((z l : ZMod (p ^ n))).val : ℤ)) =
      ev (ResidueField p) dep (integerPoint p (ResidueField p) z) :=
  w560388.w846893.w480998 fun l =>
    w560388.w846893.w049429 (G.w764462.w350706 (hdepth l) _)

private theorem constraint_le_truncation [DecidableEq ι] (N N' : ℝ) :
    ∀ x : Word (Constraint ι (ι → ℤ)), polynomialConstraint p dep N N' x ≤
      truncatedSpace p dep (ResidueField p) 1 N'
  | .atom (.t _ _ _) => inf_le_right
  | .atom (.c _ _) => inf_le_right
  | .sup x _ => inf_le_left.trans (constraint_le_truncation N N' x)
  | .inf x y => sup_le (constraint_le_truncation N N' x) (constraint_le_truncation N N' y)
end Spaces

-- Project 11 · P.M77216 · lines 43–54
-- The two maps on a join act on its labels and on its common cutoff.
section Words
variable {ι : Type}

private theorem map_threshold_join {V V' : Type} (e : ℝ) (g : V → V') (w : V) (ws : List V)
    (T : Finset ι) (c : ℝ) :
    ((thresholdJoin w ws T c).map (shrinkConstraint e)).map (G.w984794 g) =
      thresholdJoin (g w) (ws.map g) T ((1 - e) * c - e) := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    simp only [thresholdJoin, w689164.v350108, List.map_cons, List.foldr_cons] at ih ⊢
    exact congrArg (w689164.sup _) ih

-- Project 11 · P.M77216 · lines 56–64
-- Every atom of the mapped word satisfies the admissibility test.
private theorem mapped_word_admissible {V : Type} (e : ℝ) (g : V → ι → ℤ) {k : ℕ} {K : Word (Constraint ι V)}
    (hK : K.v783589 (w667447.v364617 k)) : ((K.map (shrinkConstraint e)).map (G.w984794 g)).v783589 admissible := by
  have h : (K.map (shrinkConstraint e)).v783589 fun a => admissible (G.w984794 g a) :=
    w689164.v783589.v011456 (fun a ha => by
      cases a with
      | t z T θ => exact ha.1
      | c ω γ => exact ha.1) hK
  exact w689164.v783589.v011456 (fun _ ha => ha) h
end Words

-- Project 11 · P.M77216 · lines 66–84
-- Identify the value of a word at the prime with the evaluation of
-- its reduced labels on the geometric point. Check the two atom types.
section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ}
  {X : G.w536022 dep → w080701.w131897 → ZMod (p ^ n)}

private theorem word_value_eq_level_eval (d : CoordinateData ζ κ (level dep) X)
    (Y : ExtendedPoint p W.M (level dep) κ)
    (hY : Y.tow207321 = d.w281695) {s : Parameters} {P : BoxParameters} {σ : ℝ} (hne : Nonempty (G.w036615 dep))
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {V : Type} (y : V → ι → ℤ)
    (x : Word (Constraint ι V)) :
    G.w634623 s ζ X σ y x =
      (x.map (G.w984794 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))).eval (originalAtom Y.tow207321 P) := by
  unfold G.w634623
  rw [w689164.w979088, w689164.v803917, hY]
  congr 1
  funext a
  cases a with
  | t z T θ => exact G.w762771.w707343 d hne hA hN hΔ _ T θ
  | c ω γ => exact G.w762771.w229157 d hne hA hN hΔ ω γ
end Prime

-- Project 11 · P.M77216 · lines 86–102
-- Set F = auxiliaryHeight c n E. The bound relates a and b to F.
-- The width is e / (2b), where e = 1/E.
theorem combineLocalBounds : FinalComparisonInput := by
  intro scale extend approximate cells upper lower unit transfer bound ι _ _ dep n c E hne hdepth hc hE
  obtain ⟨ha3, hexp, hmass, hheight⟩ := bound ι dep n c E (logRadius (c * n))
    (Fintype.card (WittCoordIdx dep)) (auxiliaryHeight c n E) hne hdepth hc hE rfl rfl rfl
  set b : ℝ := (Fintype.card (WittCoordIdx dep) : ℝ) with hb
  set a : ℝ := (logRadius (c * n) : ℝ) with ha
  set F : ℝ := (auxiliaryHeight c n E : ℝ) with hF
  have hasCoordinate : Nonempty (G.w036615 dep) := ⟨⟨(hne.some, 0), (hdepth hne.some).1⟩⟩
  have hb1 : 1 ≤ Fintype.card (WittCoordIdx dep) := Fintype.card_pos_iff.2 hasCoordinate
  have hbOne : (1 : ℝ) ≤ b := by rw [hb]; exact_mod_cast hb1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hdepth hne.some).1.trans_le (hdepth hne.some).2
  have hE4 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  set e : ℝ := 1 / (E : ℝ) with he
  have he0 : 0 < e := by positivity
  have heQuarter : e ≤ 1 / 4 := by rw [he]; exact one_div_le_one_div_of_le (by norm_num) hE4
  have hna : 0 < (n : ℝ) * a := by positivity

  -- Project 11 · P.M77216 · lines 103–133 · adapted
  -- The height estimates imply 5b ≤ F and 2bna ≤ Fe. These inequalities
  -- control the two normalizations below.
  let s : Parameters := ⟨n * a, e / (2 * b), hna, by positivity⟩
  obtain ⟨hFive, hA_le, hε_le, hN_le, hFN⟩ :=
    LocalEstimate.normalization_parameters hbOne hn1 ha3 hE4 he hheight
  refine ⟨s, hA_le, hε_le, hN_le, hFN, ?_⟩

  -- Project 11 · P.M77216 · lines 134–159 · adapted
  -- With σ ≥ (k + 1) F² the scale inequalities apply. In particular
  -- σ ≥ 5, so the prime bound p ≥ σ³ excludes p = 2.
  intro p _ _ W ζ σ X V y k hk ex hIndependent hσ hp
  have hσ' : ((k : ℝ) + 1) * F ^ 2 ≤ σ := by rw [hF]; exact_mod_cast hσ
  obtain ⟨hσFive, hLarge⟩ :=
    LocalEstimate.scale_from_normalization hbOne hFive hk he hheight hσ'
  have hσpos : 0 < σ := by linarith
  have sizes : SizeHypotheses (Fintype.card (WittCoordIdx dep)) n a e σ :=
    ⟨hb1, (hdepth hne.some).1.trans_le (hdepth hne.some).2, ⟨he0, heQuarter⟩, ⟨ha3, hexp⟩, hLarge⟩
  set P := boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ with hP
  obtain ⟨h80, -, -, -, -, -, -, hCutoff⟩ := scale _ n a e σ P sizes rfl
  have hp125 : (125 : ℝ) ≤ p := by
    have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hσFive 3
    norm_num at h5
    linarith only [h5, hp]
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hp125
  have hleDepth : ∀ l, dep l ≤ n := fun l => (hdepth l).2

  -- Project 11 · P.M77216 · lines 160–180
  -- Choose a common precision D for the original approximation and
  -- the grid lift. Use the Witt action to assemble the local data.
  have lt : ∀ β : WittCoordIdx dep, level dep β < n := fun β => lt_of_lt_of_le β.2 (hdepth β.1.1).2
  obtain ⟨blocks⟩ := ex.blocks (level dep) X lt hIndependent
  let d : CoordinateData ζ (σ ^ 2) (level dep) X := ⟨ex, lt, hIndependent, blocks⟩
  obtain ⟨Y, hY⟩ := extend p W n ζ (σ ^ 2) (WittCoordIdx dep) (level dep) X d
  obtain ⟨cost, eventuallyApprox⟩ := d.w717544 hp2
  obtain ⟨D, ⟨wd⟩, hD⟩ :=
    (eventuallyApprox.and (approximate p (WittCoordIdx dep) (level dep) W.M (σ ^ 2) Y.tow207321 P cost (1 / (4 * σ))
      (by positivity))).exists
  obtain ⟨M⟩ := hD (by rw [hY]; exact wd)
  obtain ⟨π, pointPolynomial, hdist, hcell⟩ := cells p ι dep
  have hRadius : 0 ≤ P.R + P.Δ := by
    have hR : P.R = σ ^ 2 := rfl
    rw [hR]
    linarith only [sq_nonneg σ, h80, hbOne]
  obtain ⟨Z⟩ := hcell W.M (σ ^ 2) Y.tow207321 P D (1 / (4 * σ)) hRadius (hCutoff.trans_le hp) M
  let S : LocalData p dep n a e σ := ⟨hdepth, sizes, hp, W.M, Y, pointPolynomial, ⟨π, hdist⟩, Z⟩
  have hA : P.A = s.A * σ := rfl
  have hPN : P.N = s.N * σ := rfl
  have hΔ : P.Δ = s.ε * P.N := rfl
  have hNpos : 0 < P.N := by rw [hPN]; exact mul_pos s.w161285 hσpos
  have eval_eq := word_value_eq_level_eval d Y hY hasCoordinate hA hPN hΔ y

  -- Project 11 · P.M77216 · lines 181–187
  -- Multiplication by the nonnegative height preserves the elementary
  -- relative length inequalities.
  have hF0 : 0 ≤ F := by linarith
  refine ⟨fun _ _ => mul_nonneg hF0 (w919496.w858848 _ _), fun _ _ _ => ?_,
    fun _ _ _ => ?_, ?_, ?_⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (w919496.w668624 _ _ _) hF0
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (w919496.w449074 _ _ _) hF0

  -- Project 11 · P.M77216 · lines 188–215 · adapted
  -- The upper bound costs 5b / σ. After multiplying by F this is at
  -- most 1/k. Use the slack to transfer the vanishing hypothesis.
  · intro z w ws T T' a' c' hT hTT' hyp
    rw [eval_eq, eval_eq, map_threshold_join]
    have key := upper p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ))
      (fun l => (((y w l : ZMod (p ^ n))).val : ℤ))
      (ws.map fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
      T T' ((1 - e) * (c' - a') - e) ((1 - e) * a' - e) hT hTT' (fun Q hQ hVanishing => ?_)
    · rw [show (1 - e) * (c' - a') - e + ((1 - e) * a' - e) + e = (1 - e) * c' - e by ring] at key
      exact LocalEstimate.normalize_relative_upper hF0 hFive hk hσpos hσ' key
    · have hQ' : Q ∈ truncatedSpace p dep (ResidueField p) 1 ((1 + 3 * e) * ((1 - e) * (s.N * σ))) := by
        refine openWeight_mono ?_ hQ
        rw [← hPN]
        linarith only [mul_nonneg (mul_nonneg he0.le hNpos.le) (by linarith : 0 ≤ 1 - 3 * e)]
      have h0 := hyp Q hQ' fun v hv' => by
        refine vanishing_antitone (θ := ((1 - e) * (c' - a') - e) * P.N) ?_ ?_
        · rw [← hPN]
          linarith only [mul_nonneg (mul_nonneg he0.le hNpos.le) (by linarith : 0 ≤ 1 - 2 * e)]
        · rw [G.w762771.w053617 hleDepth]
          refine hVanishing _ ?_
          rcases List.mem_cons.1 hv' with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
      rw [← evaluation_mod_prime_power hleDepth] at h0
      exact h0

  -- Project 11 · P.M77216 · lines 216–237 · adapted
  -- For the lower bound the mapped word has at most k leaves. Its
  -- scaled loss is at most one. The input hmass gives scaled mass ≥ 2.
  · intro z T a' K Q hT ha' hK hwK hQ hA
    rw [eval_eq, eval_eq]
    have hx : e ≤ (1 - e) * a' - e := by
      linarith only [mul_nonneg (by linarith : 0 ≤ 1 - e) (by linarith : 0 ≤ a' - 3 * e),
        mul_nonneg he0.le (by linarith : 0 ≤ 1 - 3 * e)]
    have key := lower p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) T
      ((1 - e) * a' - e)
      ((K.map (shrinkConstraint e)).map (G.w984794 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))) hT hx
      (mapped_word_admissible e _ hK) (fun G' hG' => ?_)
    · set K' := (K.map (shrinkConstraint e)).map (G.w984794 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
        with hK'
      have hw : (leafCount K' : ℝ) ≤ k := by
        rw [hK', leafCount_map, leafCount_map]
        exact_mod_cast hwK
      exact LocalEstimate.normalize_relative_lower hF0 (by linarith) hFive hσpos hσ' hw hmass key

    -- Project 11 · P.M77216 · lines 238–250
    -- Divide locally by the nonvanishing polynomial Q. Transfer Q · H
    -- using the congruent points and put the residual in the other
    -- summand of the polynomial constraint.
    · have hQ' :
          ev (ResidueField p) dep
            (integerPoint p (ResidueField p) fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) Q ≠ 0 := by
        rw [evaluation_mod_prime_power hleDepth]
        exact hQ
      obtain ⟨H, hH, hGH⟩ := unit p ι dep _ Q G' (2 * e * P.N) hQ'
      obtain ⟨h, hmem⟩ := hA H (closedWeight_le_open (by
        rw [← hPN]
        linarith only [mul_pos (mul_pos he0 hNpos) (show 0 < 1 - 3 * e by linarith)]) hH)
      have hFH := transfer p ι V dep (s.N * σ) e y
        (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) K
        (fun v l => (G.w764462.w350706 (hdepth l).2 _).symm) ⟨Q * H, h⟩ hmem
      rw [show G' = Q * H + (G' - Q * H) by ring]
      exact Submodule.add_mem_sup hFH ⟨hGH, Submodule.sub_mem _ hG' (constraint_le_truncation _ _ _ hFH)⟩

end RationalAbcReading.Original
