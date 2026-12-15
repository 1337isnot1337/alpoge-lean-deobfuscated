/- Reading edition
Lifts approximations modulo an ideal span to higher powers of that span inside a
multiplicative filtration, then uses this to assemble tower-stage and overall reduction
statements from their hypotheses.
-/

module
public import P.Consequences.T.TorsionMultiplicityEstimateFramework
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section
namespace ArithmeticResults.EllipticTorsionTheory
open MvPowerSeries IsLocalRing

theorem exists_lift_mod_span_pow {B S : Type} [CommRing B] [Algebra ℂ B] [CommRing S] (ι : B →+* S) {R : ℕ → Submodule ℂ B}
    {m n : ℕ} {L : Set B} (mul : ∀ a b, R a * R b ≤ R (a + b)) (hL : L ⊆ R m) {u : B} (hu : u ∈ R m) (unit : IsUnit (ι u))
    (h₀ : ∀ y, ∃ h ∈ R n, ι h - y ∈ Ideal.span (ι '' L)) (s : ℕ) :
    ∀ y, ∃ h ∈ R (n + s * m), ι h - y ∈ Ideal.span (ι '' L) ^ (s + 1) := by
  induction s with
  | zero => simpa using h₀
  | succ s ih =>
    have key : ∀ a ∈ Ideal.span (ι '' L), ∀ c, ∃ h ∈ R (n + s * m + m), ι h - c * a ∈ Ideal.span (ι '' L) ^ (s + 1 + 1) := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem a ha =>
        intro c
        obtain ⟨l, hl, rfl⟩ := ha
        obtain ⟨h, h₁, h₂⟩ := ih c
        exact ⟨h * l, mul _ _ (Submodule.mul_mem_mul h₁ (hL hl)), by
          rw [map_mul, ← sub_mul, pow_succ]
          exact Ideal.mul_mem_mul h₂ (Ideal.subset_span ⟨l, hl, rfl⟩)⟩
      | zero => exact fun c => ⟨0, zero_mem _, by simp⟩
      | add a b _ _ ha hb =>
        intro c
        obtain ⟨h, h₁, h₂⟩ := ha c
        obtain ⟨h', h₁', h₂'⟩ := hb c
        exact ⟨h + h', add_mem h₁ h₁', by rw [map_add, mul_add, add_sub_add_comm]; exact add_mem h₂ h₂'⟩
      | smul d a _ ha => exact fun c => by rw [smul_eq_mul, ← mul_assoc]; exact ha _
    intro y
    obtain ⟨y, rfl⟩ := unit.dvd (a := y)
    obtain ⟨h, h₁, h₂⟩ := ih y
    obtain ⟨h', h₁', h₂'⟩ := key _ (Ideal.pow_le_self s.succ_ne_zero h₂) (-ι u)
    refine ⟨h * u + h', by
      rw [add_one_mul, ← add_assoc]
      exact add_mem (mul _ _ (Submodule.mul_mem_mul h₁ hu)) h₁', ?_⟩
    convert h₂' using 1
    rw [map_add, map_mul]
    ring

theorem filtration_surjectivity_holds : MultiplicityCountFromOrder := by
  classical
  rintro ord B Γ _ _ _ ι R m T mul rank ⟨u, hu, unit⟩ int iso
  choose M hM using iso
  obtain ⟨n, hn⟩ := int (Finset.univ.sup M)
  obtain ⟨L, hL⟩ : ∃ L, L = {h | h ∈ R m ∧ ∀ γ', (T : ℕ∞) ≤ (ι γ' h).order} := ⟨_, rfl⟩
  let ι' : B →+* Γ → BivariatePowerSeries ℂ := RingHom.pi fun γ => ι γ
  have all := exists_lift_mod_span_pow ι' (n := n) (L := L) mul (fun h hh => (hL ▸ hh).1) hu (Pi.isUnit_iff.2 unit) fun y => by
    obtain ⟨h, h₁, h₂⟩ := hn y
    refine ⟨h, h₁, Finset.univ_sum_single (ι' h - y) ▸ Ideal.sum_mem _ fun γ _ => ?_⟩
    have : (ι' h - y) γ ∈ Ideal.span (ι γ '' L) := hL ▸ hM γ ((ord _ _).2.1
      (le_trans (Nat.cast_le.2 (Finset.le_sup (f := M) (Finset.mem_univ γ))) (h₂ γ)))
    generalize (ι' h - y) γ = a at this
    induction this using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨l, hl, rfl⟩ := ha
      rw [← one_mul (ι γ l), show ι γ l = ι' l γ from rfl, Pi.single_mul_left]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, hl, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb => exact Pi.single_add (f := fun _ => BivariatePowerSeries ℂ) γ a b ▸ add_mem ha hb
    | smul c a _ ha => exact smul_eq_mul c a ▸ Pi.single_mul (α := fun _ => BivariatePowerSeries ℂ) γ c a ▸ Ideal.mul_mem_left _ _ ha
  have bound : ∀ j, Fintype.card Γ * (T * (j + 1) * (T * (j + 1))) ≤ (2 * (n + (2 * j + 1) * m) + 1) ^ 2 := fun j => by
    obtain ⟨k, hk⟩ : ∃ k, k = T * (j + 1) := ⟨_, rfl⟩
    let Φ : R (n + (2 * j + 1) * m) →ₗ[ℂ] Γ × Fin k × Fin k → ℂ := LinearMap.pi fun q =>
      coeff (Finsupp.single 0 q.2.1.1 + Finsupp.single 1 q.2.2.1) ∘ₗ (ι q.1).toLinearMap ∘ₗ Submodule.subtype _
    have jet_block_map_eq_top : Function.Surjective Φ := fun c => by
      obtain ⟨y, hy⟩ : ∃ y : Γ → BivariatePowerSeries ℂ, ∀ γ (a b : Fin k),
          coeff (Finsupp.single 0 a.1 + Finsupp.single 1 b.1) (y γ) = c (γ, a, b) :=
        ⟨fun γ μ => if h : μ 0 < k ∧ μ 1 < k then c (γ, ⟨_, h.1⟩, ⟨_, h.2⟩) else 0, fun γ a b =>
          (dif_pos ⟨by simp, by simp⟩).trans (congrArg c (Prod.ext rfl (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))))⟩
      obtain ⟨h, h₁, h₂⟩ := all (2 * j + 1) y
      refine ⟨⟨h, h₁⟩, funext fun ⟨γ, a, b⟩ => ?_⟩
      have le : Ideal.span (ι' '' L) ≤ (maximalIdeal (BivariatePowerSeries ℂ) ^ T).comap (Pi.evalRingHom (fun _ => BivariatePowerSeries ℂ) γ) :=
        Ideal.span_le.2 (by
        rintro _ ⟨l, hl, rfl⟩
        exact (ord _ _).2.1 ((hL ▸ hl).2 γ))
      have h₃ := Ideal.le_comap_pow _ _ (Ideal.pow_right_mono le _ h₂)
      rw [← pow_mul] at h₃
      have h₄ := coeff_of_lt_order (d := Finsupp.single 0 a.1 + Finsupp.single 1 b.1) (lt_of_lt_of_le (Nat.cast_lt.2 (by
        rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
        linarith [a.2, b.2])) ((ord _ _).2.2 h₃))
      exact (sub_eq_zero.1 ((map_sub _ (ι γ h) (y γ)).symm.trans h₄)).trans (hy γ a b)
    have := (LinearMap.rank_le_of_surjective Φ jet_block_map_eq_top).trans (rank _)
    rw [rank_fun', Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hk] at this
    exact_mod_cast this
  by_contra hlt
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * n + 1 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = 8 * m * c + c + 1 := ⟨_, rfl⟩
  have h₁ := (bound (8 * m * c + c)).trans (Nat.pow_le_pow_left (by nlinarith : _ ≤ 4 * m * j + c) 2)
  have h₂ := Nat.mul_le_mul_right (j * j) (Nat.succ_le_of_lt (not_le.1 hlt))
  have h₃ : j * j = 8 * m * c * j + (c + 1) * j := by rw [← add_mul, ← add_assoc, ← hj]
  have h₄ : (c + 1) * (c + 1) ≤ (c + 1) * j := Nat.mul_le_mul_left _ (by omega)
  rw [← hj] at h₁
  rw [Nat.succ_eq_add_one] at h₂
  nlinarith

theorem main_reduction_holds : SectionDichotomyFromJetEstimates := by
  classical
  intro ord towerCombinationSystem trans diagonal_equalizer_stable count zeros additionLawsExistIff tr int Λ η θ hθ N T P x₀ Γ _ x f hf hAtZero3 aut hValEq hx dist
  replace additionLawsExistIff := additionLawsExistIff Λ η θ hθ
  have hEqOfFEq := ((additionLawsExistIff N).1 f hf).1
  choose ι inj hι using fun x => (towerCombinationSystem x).1
  have val : ∀ y, ∀ g ∈ entireFunctions, constantCoeff (taylorSeries3 y g) = g y := fun y g hg => by
    simpa using (((towerCombinationSystem y).2 g hg).2.2 0 0).symm
  obtain ⟨n, U, g, h, hU, topColumn, hgh, id⟩ := tr Λ η θ hθ N Γ (fun γ => x₀ + x γ) f hf
  have he := fun i => ((additionLawsExistIff _).1 _ (hgh i).2).1
  have : ∀ γ, ∃ U' : BivariatePowerSeries (BivariatePowerSeries ℂ), IsUnit U' ∧
      shift (taylorSeries3 x₀ f) * U' = ∑ i, C (taylorSeries3 0 (g i)) * map C (taylorSeries3 (x₀ + x γ) (h i)) := fun γ => by
    obtain ⟨e, e₁, e₂⟩ := aut _ (hx γ)
    refine trans _ f (fun q => e (x₀ + q.1 + q.2) * U (q.1, x₀ + x γ + q.2)) g h x₀ _ hEqOfFEq (fun q _ => ?_)
      (mul_ne_zero (e₂ _).1 (by simpa using topColumn γ)) (fun i => ⟨(hgh i).1, he i⟩) fun a ε => ?_
    · exact ((e₁ _ trivial).comp ((analyticAt_const.add analyticAt_fst).add analyticAt_snd)).mul
        ((hU _ trivial).comp (analyticAt_fst.prod (analyticAt_const.add analyticAt_snd)))
    · rw [← id, ← mul_assoc, mul_comm (f _), ← (e₂ _).2]
      congr 2
      ring
  choose U' unit hU' using this
  refine (diagonal_equalizer_stable Γ _ _ T U' _ _ (fun e => hAtZero3 (congrArg Subtype.val (inj x₀ ((hι x₀ ⟨f, hEqOfFEq⟩).trans (e.trans (map_zero _).symm)))))
    hValEq unit hU').symm.imp (fun iso => ?_) ?_
  · obtain ⟨i₁, i₂⟩ := int Λ η θ hθ Γ (fun γ => x₀ + x γ) fun γ γ' h => dist γ γ' (by simpa using h)
    refine count entireFunctions Γ (fun γ => ι (x₀ + x γ)) (fun n => (thetaProductSpace Λ η n).comap entireFunctions.val.toLinearMap) _ T
      (fun a b => Submodule.mul_le.2 fun _ h₁ _ h₂ => (additionLawsExistIff a).2.1 b (Submodule.mul_mem_mul h₁ h₂))
      (fun n => (LinearMap.rank_le_of_injective (entireFunctions.val.toLinearMap.restrict fun _ h => h) fun _ _ e =>
        Subtype.ext (Subtype.ext (congrArg Subtype.val e :))).trans (additionLawsExistIff n).2.2) ?_ (fun M => ?_) fun γ => ?_
    · obtain ⟨u, u₁, secondVolume⟩ := i₁ (N + 1)
      have uniformizer_valuation_eq := ((additionLawsExistIff _).1 u u₁).1
      exact ⟨⟨u, uniformizer_valuation_eq⟩, u₁, fun γ => isUnit_iff_constantCoeff.2 (Ne.isUnit (by rw [hι, val _ _ uniformizer_valuation_eq]; exact secondVolume γ))⟩
    · obtain ⟨n, hn⟩ := i₂ M
      refine ⟨n, fun y => ?_⟩
      obtain ⟨u, u₁, secondVolume⟩ := hn y
      exact ⟨⟨u, ((additionLawsExistIff _).1 u u₁).1⟩, u₁, fun γ => by rw [hι]; exact secondVolume γ⟩
    · obtain ⟨M, hM⟩ := iso γ
      refine ⟨M, hM.trans (Ideal.span_mono ?_)⟩
      rintro _ ⟨c, hc, rfl⟩
      have e : ∀ y, ι y (∑ i, c i • ⟨h i, he i⟩) = ∑ i, c i • taylorSeries3 y (h i) := fun y =>
        (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => by rw [map_smul, hι])
      exact ⟨_, ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hgh i).2, fun γ' => (e _).symm ▸ hc γ'⟩, e _⟩
  rintro ⟨v, v0, hWitness⟩
  have iter : ∀ i k, ∀ g ∈ entireFunctions, (partialDeriv i)^[k] g ∈ entireFunctions ∧
      taylorSeries3 x₀ ((partialDeriv i)^[k] g) = (pderiv i)^[k] (taylorSeries3 x₀ g) := fun i k => by
    induction k with
    | zero => exact fun g hg => ⟨hg, rfl⟩
    | succ k ih =>
      intro g hg
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← (((towerCombinationSystem x₀).2 g hg).1 i).2]
      exact ih _ (((towerCombinationSystem x₀).2 g hg).1 i).1
  have line : ∀ t : ℂ, (T : ℕ∞) ≤ (taylorSeries3 (x₀ + t • v) f).order := fun t => nat_le_order fun μ hμ => by
    obtain ⟨a₁, a₂⟩ := iter 1 (μ 1) f hEqOfFEq
    obtain ⟨b₁, b₂⟩ := iter 0 (μ 0) _ a₁
    have := Complex.hasSum_taylorSeries_of_entire (f := fun t : ℂ => (partialDeriv 0)^[μ 0] ((partialDeriv 1)^[μ 1] f) (x₀ + t • v))
      (fun t => (b₁ _ trivial).differentiableAt.comp t (by fun_prop)) 0 t
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hμ
    simp only [((towerCombinationSystem x₀).2 _ b₁).2.2, b₂, a₂, fun k => show constantCoeff ((directionalDeriv3 v)^[k] ((pderiv 0)^[μ 0]
      ((pderiv 1)^[μ 1] (taylorSeries3 x₀ f)))) = 0 from hWitness μ k hμ.le, smul_zero] at this
    exact mul_eq_zero_of_right _ (this.unique hasSum_zero)
  refine ⟨![v 1, -v 0], fun e => v0 (funext (Fin.forall_fin_two.2 ⟨by simpa using congrFun e 1, congrFun e 0⟩)),
    fun i hi Γ' _ y hy dist' => ?_⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hAtZero3
  refine (zeros Λ η θ hθ N T _ Γ' (fun γ => z i + ![v 1, -v 0] ⬝ᵥ (x₀ + y γ - z) / ![v 1, -v 0] i) (((additionLawsExistIff N).1 f hf).2 z i)
    (fun γ γ' h => dist' γ γ' ?_) fun γ k hk => ?_).resolve_left fun e => hz (by simpa using congrFun e (z i))
  · rwa [add_sub_add_left_eq_sub, ← sub_div, ← dotProduct_sub, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] at h
  generalize ht : z i + ![v 1, -v 0] ⬝ᵥ (x₀ + y γ - z) / ![v 1, -v 0] i = t
  obtain ⟨s, hs⟩ : ∃ s : ℂ, Function.update z i t = x₀ + s • v + y γ := by
    subst ht
    revert hi
    refine Fin.forall_fin_two (p := fun i => ![v 1, -v 0] i ≠ 0 → ∃ s : ℂ, Function.update z i
      (z i + ![v 1, -v 0] ⬝ᵥ (x₀ + y γ - z) / ![v 1, -v 0] i) = x₀ + s • v + y γ) |>.2 ⟨fun hi => ?_, fun hi => ?_⟩ i
    · have hi : v 1 ≠ 0 := hi
      refine ⟨(z 1 - x₀ 1 - y γ 1) / v 1, funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩ <;>
        simp [dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring
    · have hi : v 0 ≠ 0 := neg_ne_zero.1 hi
      refine ⟨(z 0 - x₀ 0 - y γ 0) / v 0, funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩ <;>
        simp [dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring
  obtain ⟨e, e₁, e₂⟩ := aut _ (hy γ)
  have o : (T : ℕ∞) ≤ (taylorSeries3 (Function.update z i t) f).order := by
    rw [hs, ← ((towerCombinationSystem _).2 f hEqOfFEq).2.1, funext fun w => (e₂ w).2]
    refine le_of_le_of_eq ?_ (congrArg order (hι _ (⟨e, e₁⟩ * ⟨f, hEqOfFEq⟩)))
    rw [map_mul, hι, hι]
    exact ((line s).trans le_add_self).trans le_order_mul
  rw [← (ord _ _).1.1 o (Pi.single i 1) k hk, ← ((towerCombinationSystem _).2 f hEqOfFEq).2.2, ← add_zero t, ← congrFun (iteratedDeriv_comp_const_add k _ t) 0,
    add_zero]
  refine congrArg (iteratedDeriv k · 0) (funext fun w => congrArg f (funext fun j => ?_))
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

end ArithmeticResults.EllipticTorsionTheory
