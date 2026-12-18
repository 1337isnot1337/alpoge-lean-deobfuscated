/- Reading edition
Defines degree_blockSum_ge u φ k t, which replaces each coordinate x with x.1 < k by
(u x) * e x + φ x t e and leaves the other coordinates unchanged. Warning: despite its name,
degree_blockSum_ge involves no degree, no block sum, and no ≥; it is a prefix triangular
transform. Proves triangular_transform_injective: if φ x t depends only on coordinates strictly
below x, then degree_blockSum_ge u φ k t is injective. Proves cone_sum_split_at_rank: for
IsDecreasingProfile A and Uniform2 G, coneSum2 S n A G splits as the ⊞₂-sum of the cone sums over
x.1 < l and l ≤ x.1. Proves dist_contract_prefix_step_le: given IsDecreasingProfile A,
A x 0 μ ≤ ϱ on admissibleWindow p, (B l).Is (G l), dist (partitionValue W (G l))
(partitionValue W (G' l)) ≤ η₁ l, determinedBy T (G' l), determinedBy of the prefix of E by
G' l, Uniform2 of the suffix pair of E and G' l, φ depending only on strictly lower coordinates,
a point y₀ with (B l).On2 y₀ within η₂ l of the transformed prefix cone sum, and a point z₀ with
(B l).IsAdapted W z₀ within η₂ l of the suffix cone sum, the distance from addScaledSignedDigits
W (B l) ϱ applied to the cone sum transformed below l + 1 to the cone sum transformed below l is
at most 2 * ϱ * η₁ l + 4 * η₂ l. Warning: affine_height_le_projection_add_const states no affine
height bound; it names two unrelated facts, agreement of e and e' on lower coordinates and
determinedBy of the prefix of E by G' l.
-/

module

public import P.Zeta.S.SingleContractionOfTwistedCone
import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
import P.CoordinateModels.W.WindowSchemeGeneratorCone
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.TriangularPrefix

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.GridApproximation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

def degree_blockSum_ge {n r : ℕ} {ν Θ : Type} (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n)) (k : ℕ) (t : Θ)
    (e : Fin (r + 1) × ν → ZMod (p ^ n)) : Fin (r + 1) × ν → ZMod (p ^ n) :=
  fun x => if (x.1 : ℕ) < k then (u x : ZMod (p ^ n)) * e x + φ x t e else e x

theorem triangular_transform_injective {n r : ℕ} {ν Θ : Type} (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : Fin (r + 1) × ν → ZMod (p ^ n)), (∀ x', x'.1 < x.1 → X x' = X' x') → φ x t X = φ x t X')
    (k : ℕ) (t : Θ) : Function.Injective (degree_blockSum_ge (p := p) u φ k t) := by
  intro e e' h
  suffices H : ∀ m : ℕ, ∀ x : Fin (r + 1) × ν, (x.1 : ℕ) < m → e x = e' x by
    funext x
    exact H _ x (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
  | succ m ih =>
    intro x hx
    have affine_height_le_projection_add_const : ∀ x', x'.1 < x.1 → e x' = e' x' := fun x' hx' =>
      ih x' (lt_of_lt_of_le (Fin.lt_def.1 hx') (Nat.lt_succ_iff.1 hx))
    have hx' := congrFun h x
    simp only [degree_blockSum_ge] at hx'
    split_ifs at hx' with hk
    · rw [hφ x t e e' affine_height_le_projection_add_const] at hx'
      exact (Units.mul_right_inj (u x)).1 (add_right_cancel hx')
    · exact hx'

theorem cone_sum_split_at_rank (S : Scheme2 D) {n r : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    {A : Fin (r + 1) × ν → ℕ → ℝ → ℝ≥0} (hA : ∀ x, ZeroEstimates.IsDecreasingProfile n (A x))
    {G : SampleDomain → Fin (r + 1) × ν → ZMod (p ^ n)} (hG : Uniform2 G) (l : Fin (r + 1)) :
    ZeroEstimates.Cone.coneSum2 S n A G =
      ZeroEstimates.Cone.coneSum2 S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x) (fun ω x => G ω x) ⊞₂
        ZeroEstimates.Cone.coneSum2 S n (fun x : {x : Fin (r + 1) × ν // l ≤ x.1} => A x) (fun ω x => G ω x) := by
  obtain ⟨ℒ, hFamilySpec, hmem, -, -⟩ := S.exists_common_flat_orthogonal_cone (E := fun x ω => G ω x) hG
  have hu : ∀ x, ZeroEstimates.layeredDigitSum S n (A x) (fun ω => G ω x) ∈ ℒ :=
    fun x => hmem x _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone S (hA x))
  have huniv : (Finset.univ : Finset (Fin (r + 1) × ν)) =
      Finset.univ.map (Function.Embedding.subtype fun x : Fin (r + 1) × ν => x.1 < l) ∪
        Finset.univ.map (Function.Embedding.subtype fun x : Fin (r + 1) × ν => l ≤ x.1) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff,
      Function.Embedding.coe_subtype]
    rcases lt_or_ge x.1 l with h | h
    · exact Or.inl ⟨⟨x, h⟩, rfl⟩
    · exact Or.inr ⟨⟨x, h⟩, rfl⟩
  have hd : Disjoint (Finset.univ.map (Function.Embedding.subtype fun x : Fin (r + 1) × ν => x.1 < l))
      (Finset.univ.map (Function.Embedding.subtype fun x : Fin (r + 1) × ν => l ≤ x.1)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype] at h1 h2
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact absurd a.2 (not_lt.2 (hb ▸ b.2))
  simp only [ZeroEstimates.Cone.coneSum2]
  rw [huniv, hFamilySpec.cone_sum_union hd (fun i _ => hu i), hFamilySpec.cone_sum_map _ (fun i _ => hu _),
    hFamilySpec.cone_sum_map _ (fun i _ => hu _)]
  rfl

theorem dist_contract_prefix_step_le (S : Scheme2 D) {n r : ℕ} {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ]
    {A : Fin (r + 1) × ν → ℕ → ℝ → ℝ≥0} (hA : ∀ x, ZeroEstimates.IsDecreasingProfile n (A x)) {ϱ : ℝ≥0}
    (hAZeroLeRhoOnWindow : ∀ x, ∀ μ ∈ admissibleWindow p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → SignedDigitExpansion) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, SampleDomain → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, SampleDomain → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (partitionValue W (G l)) (partitionValue W (G' l)) ≤ η₁ l)
    {T : SampleDomain → Θ} {E : SampleDomain → Fin (r + 1) × ν → ZMod (p ^ n)} (hT : ∀ l, determinedBy T (G' l))
    (affine_height_le_projection_add_const : ∀ l, determinedBy (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => E ω x) (G' l))
    (hU : ∀ l, Uniform2 (pair2 (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => E ω x) (G' l)))
    (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : Fin (r + 1) × ν → ZMod (p ^ n)), (∀ x', x'.1 < x.1 → X x' = X' x') → φ x t X = φ x t X')
    (hNearFixed3 : ∀ l, ∃ y₀ : W.M.F, (B l).On2 y₀ ∧
      dist (ZeroEstimates.Cone.coneSum2 S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)) y₀ ≤ η₂ l)
    (hNearAdapted2 : ∀ l, ∃ z₀ : W.M.F, (B l).IsAdapted W z₀ ∧
      dist (ZeroEstimates.Cone.coneSum2 S n (fun x : {x : Fin (r + 1) × ν // l ≤ x.1} => A x) fun ω x => E ω x) z₀ ≤ η₂ l)
    (l : Fin (r + 1)) :
    dist (addScaledSignedDigits W (B l) ϱ (ZeroEstimates.Cone.coneSum2 S n A fun ω x =>
        if (x.1 : ℕ) < (l : ℕ) + 1 then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x))
      (ZeroEstimates.Cone.coneSum2 S n A fun ω x =>
        if (x.1 : ℕ) < (l : ℕ) then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x) ≤
      2 * ϱ * η₁ l + 4 * η₂ l := by
  classical
  obtain ⟨hUniformSuffixAtZero, -, hI0⟩ := nondegenerate_pair_iff.1 (hU 0)
  let e0 : ({x : Fin (r + 1) × ν // (0 : Fin (r + 1)) ≤ x.1} → ZMod (p ^ n)) ≃
      (Fin (r + 1) × ν → ZMod (p ^ n)) :=
    { toFun := fun g x => g ⟨x, Fin.zero_le _⟩, invFun := fun f x => f x,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hE : Uniform2 E := hUniformSuffixAtZero.comp (uniform_fibers_equiv e0)
  have hI : Indep E (G' 0) :=
    hI0.mono (fun ω ω' h => funext fun x => congrFun h ⟨x, Fin.zero_le _⟩) (fun _ _ h => h)
  have hV : ∀ k : ℕ, Uniform2 fun ω => degree_blockSum_ge u φ k (T ω) (E ω) := by
    intro k
    let actionEquiv : Γ' 0 → (Fin (r + 1) × ν → ZMod (p ^ n)) ≃ (Fin (r + 1) × ν → ZMod (p ^ n)) := fun γ =>
      if h : ∃ ω, G' 0 ω = γ then
        Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (triangular_transform_injective u φ hφ k (T h.choose)))
      else Equiv.refl _
    have key := (Indep.shearMatrix hE hI actionEquiv).1
    convert key using 1
    funext ω
    have h : ∃ ω', G' 0 ω' = G' 0 ω := ⟨ω, rfl⟩
    dsimp only [actionEquiv]
    rw [dif_pos h, Equiv.ofBijective_apply, hT 0 _ _ h.choose_spec]
  have hPrefixUniform : Uniform2 fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) =>
      (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    let res : (Fin (r + 1) × ν → ZMod (p ^ n)) →+ ({x : Fin (r + 1) × ν // x.1 < l} → ZMod (p ^ n)) :=
      { toFun := fun g x => g x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hs : Function.Surjective res := fun g =>
      ⟨fun x => if h : x.1 < l then g ⟨x, h⟩ else 0, funext fun x => by simp [res, x.2]⟩
    have := (hV l).comp (uniform_fibers_surjective_add_hom res hs)
    convert this using 1
    funext ω x
    simp [res, degree_blockSum_ge, Fin.lt_def.1 x.2]
  have hfix : Invariant2 (G' l) (ZeroEstimates.Cone.coneSum2 S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x)
      fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)) := by
    refine Invariant2.mono (ZeroEstimates.Cone.cone_sum_fixed_by_stabilizer S (fun x => hA x) hPrefixUniform) ?_
    intro ω ω' h
    have hT' := hT l ω ω' h
    have hL := affine_height_le_projection_add_const l ω ω' h
    funext x
    have hx : E ω x = E ω' x := congrFun hL x
    show (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) = (u x : ZMod (p ^ n)) * E ω' x + φ x (T ω') (E ω')
    rw [hx, hT', hφ (x : Fin (r + 1) × ν) (T ω') (E ω) (E ω')
      (fun x' hx' => congrFun hL ⟨x', lt_trans hx' x.2⟩)]
  let f : Fin (r + 1) × ν → Γ' l → ZMod (p ^ n) := fun x γ =>
    if h : ∃ ω, G' l ω = γ then φ x (T h.choose) (E h.choose) else 0
  have hf : ∀ ω (x : Fin (r + 1) × ν), x.1 = l → f x (G' l ω) = φ x (T ω) (E ω) := by
    intro ω x hxl
    have h : ∃ ω', G' l ω' = G' l ω := ⟨ω, rfl⟩
    dsimp only [f]
    rw [dif_pos h, hT l _ _ h.choose_spec]
    have hL := affine_height_le_projection_add_const l _ _ h.choose_spec
    exact hφ x (T ω) _ _ (fun x' hx' => congrFun hL ⟨x', hxl ▸ hx'⟩)
  let u' : {x : Fin (r + 1) × ν // l ≤ x.1} → (ZMod (p ^ n))ˣ := fun x => if x.1.1 = l then u x else 1
  let φ' : {x : Fin (r + 1) × ν // l ≤ x.1} → Γ' l → ZMod (p ^ n) := fun x γ =>
    if x.1.1 = l then f x γ else 0
  have hSuccTransformUniform : Uniform2 (fun ω (x : Fin (r + 1) × ν) =>
      if (x.1 : ℕ) < (l : ℕ) + 1 then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x) := hV _
  have hTransformUniform : Uniform2 (fun ω (x : Fin (r + 1) × ν) =>
      if (x.1 : ℕ) < (l : ℕ) then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x) := hV _
  rw [cone_sum_split_at_rank S hA hSuccTransformUniform l, cone_sum_split_at_rank S hA hTransformUniform l]
  have hPrefixEq : (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) =>
      if ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)
        else E ω x) = fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    funext ω x
    have hx : ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 := by
      have := Fin.lt_def.1 x.2
      omega
    rw [if_pos hx]
  have hPrefixEq2 : (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) =>
      if ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)
        else E ω x) = fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    funext ω x
    rw [if_pos (Fin.lt_def.1 x.2)]
  have hSuffixEq : (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) =>
      if ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)
        else E ω x) = fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => (u' x : ZMod (p ^ n)) * E ω x + φ' x (G' l ω) := by
    funext ω x
    by_cases hxl : (x : Fin (r + 1) × ν).1 = l
    · have hx : ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 := by rw [hxl]; omega
      rw [if_pos hx]
      dsimp only [u', φ']
      rw [if_pos hxl, if_pos hxl, hf ω x hxl]
    · have h2 : ((x : Fin (r + 1) × ν).1 : ℕ) ≠ l := fun h => hxl (Fin.ext h)
      have h3 := Fin.le_def.1 x.2
      have hx : ¬ ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 := by omega
      rw [if_neg hx]
      dsimp only [u', φ']
      rw [if_neg hxl, if_neg hxl, Units.val_one, one_mul, add_zero]
  have hSuffixEq2 : (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) =>
      if ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)
        else E ω x) = fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => E ω x := by
    funext ω x
    rw [if_neg (not_lt.2 (Fin.le_def.1 x.2))]
  rw [hPrefixEq, hPrefixEq2, hSuffixEq, hSuffixEq2]
  have key := dist_contract_twisted_cone_le S (σ := {x : Fin (r + 1) × ν // l ≤ x.1}) (A := fun x => A x)
    (fun x => hA x) (fun x => hAZeroLeRhoOnWindow x) (hG l) (h₁ l) (F := fun ω x => E ω x) (hU l) (η₃ := 0)
    ⟨_, hfix, by rw [dist_self]⟩ (hNearFixed3 l) (hNearAdapted2 l) u' φ'
  refine le_of_le_of_eq key ?_
  ring

end ZetaTheory.GridApproximation.TriangularPrefix

end
