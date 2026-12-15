import RationalAbc.SelectionCosts
import RationalAbc.SelectionResidues
import RationalAbc.SelectionErrors
import RationalAbc.ExchangeLaw

/-!
# From simultaneous rank estimates to a raw rule estimate

The first prime precedes the admissible data. One second prime and
one local witness must then serve all compatible representatives.
Only the ranks of a finite list of expanded expressions are compared.
The relative lengths and the final allowance of 1 / m follow below.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

-- Project 11 · P.M14276 · lines 160–168
structure Preconditions {A : ArithmeticData} {n : ℕ} (S : SizeWitness A n)
    (b C : ℕ) (J t : ℝ) (Q : ℕ) : Prop where
  num : WitnessBounds S b J t
  scale : ScaleBounds n b C S.c₀ J t
  large : 100 ≤ Q
  positive : 0 < n
  depth : n ≤ Q
  power : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = requiredSizes J t Q

-- Project 11 · P.M38138 · lines 43–46, 85–88
-- The witness packages the local data. Only the numerical rank of
-- each evaluated expression and the formula for length are needed.
structure LocalRanks (D : LocalLengthModel) where
  value : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p]
    {n : ℕ} {dep : ι → ℕ} {σ : ℝ}, D.Witness p n dep σ →
      LatticeExpression (RankConstraint dep (ι → ZMod (p ^ n))) → ℝ
  length_eq : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p]
    {n : ℕ} {dep : ι → ℕ} {σ : ℝ} (s : LocalParameters) (W : D.Witness p n dep σ)
    {V : Type} (y : V → ι → ℤ) (x x' : LatticeExpression (Constraint ι V)),
      D.length s W y x x' = value W (localTest dep s p n y x) -
        value W (localTest dep s p n y x ⊓ localTest dep s p n y x')

variable {A : ArithmeticData} {D : LocalLengthModel} {T : RuleSystem}
  {threshold : T.V → ℝ} {s : LocalParameters} {m : ℕ}

-- Project 11 · P.M64596 · lines 51–56
def Approximation (R : LocalRanks D) {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : RankModel T s m dp w ε) (tests : List (LatticeExpression (RankAtom T)))
    {p : ℕ} [Fact p.Prime] [NeZero p] {σ : ℝ} (W : D.Witness p T.n T.dep σ)
    (y' : T.V → T.ι → ℤ) : Prop :=
  ∀ x ∈ tests, |L.rank (x.eval L.val) - R.value W (reduceTest T p y' x)| ≤ leafCount x * ε

-- Project 11 · P.M39455 · lines 27–35
def SimultaneousRanks (R : LocalRanks D) (T : RuleSystem) (s : LocalParameters)
    (m Q : ℕ) (J : ℝ) (tests : List (LatticeExpression (RankAtom T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → integerLogHeight M ≤ m * J →
    ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmissibleData T Q J q y e →
      ∃ L : RankModel T s m (fun v l => integerLogHeight (y v l) / J)
          (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (σ : ℝ) (W : D.Witness p T.n T.dep σ),
        ¬ (p : ℤ) ∣ q * M ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
        ∀ y', (∀ v, CompatibleRepresentative q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
          Approximation R L tests W y'

-- Project 11 · P.M39455 · lines 131–136
-- RankSelection.lean reduces this condition to an integer frame and locality.
def RankSelection (A : ArithmeticData) (R : LocalRanks D) : Prop :=
  ∀ {T : RuleSystem} {s : LocalParameters} {m Q : ℕ}
    {tests : List (LatticeExpression (RankAtom T))}
    {S : SizeWitness A T.n} {b C : ℕ} {J t : ℝ},
    Preconditions S b C J t (100 * m ^ 3) → RuleSize T s m → (100 * m ^ 3) ^ 12 ≤ Q →
    (∀ x ∈ tests, x.All (RankAtom.Bounded T m)) → (tests.map leafCount).sum ≤ 35 * m ^ 3 →
    SimultaneousRanks R T s m Q J tests

variable {R : LocalRanks D}

-- Project 11 · P.M24522 · lines 270–283
theorem compare_length {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : RankModel T s m dp w ε) {tests : List (LatticeExpression (RankAtom T))}
    (hε : 0 ≤ ε) (hw : ∀ x ∈ tests, leafCount x ≤ w)
    {p : ℕ} [Fact p.Prime] [NeZero p] {σ : ℝ} (W : D.Witness p T.n T.dep σ)
    (y' : T.V → T.ι → ℤ) (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (happrox : Approximation R L tests W y') (b b' : Bool)
    (u u' : LatticeExpression (Constraint T.ι T.V)) (h₁ : up T s b u ∈ tests)
    (h₂ : (up T s b u ⊓ up T s b' u') ∈ tests) :
    |rel L.rank (L.ev T b u) (L.ev T b' u') - D.length s W y' u u'| ≤ 2 * (w * ε) := by
  have hwidth : ∀ x ∈ tests, (leafCount x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw x hx) hε
  have e₁ := le_trans (happrox _ h₁) (hwidth _ h₁)
  have e₂ := le_trans (happrox _ h₂) (hwidth _ h₂)
  rw [R.length_eq, reduce_up T s p y' hy b u, reduce_up T s p y' hy b' u']
  exact le_of_le_of_eq (relative_error e₁ e₂) (two_mul _).symm

-- Project 11 · P.M24522 · lines 286–325
theorem raw_selection {Q : ℕ} {J : ℝ} (hH : RuleSize T s m) (hl : ∀ r ∈ T.rules, 0 ≤ threshold r.z ∧ threshold r.z ≤ T.k)
    (hJ : 0 ≤ J) (hF : SimultaneousRanks R T s m Q J (queries T threshold s)) : RawSelection D T threshold s m Q J := by
  have hT := hH.wf
  intro M hM hM_size
  obtain ⟨q, hq, hqM, hq_bound, hselect⟩ := hF M hM hM_size
  have hJ_pos : 0 < J := scale_positive hq hJ hq_bound
  refine ⟨q, hq, hqM, hq_bound, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hselect y e hV
  obtain ⟨p, hp, hp0, σ, W, hpM, hσ, hp_bound, hmatch⟩ := hL
  refine ⟨p, hp, hp0, σ, W, hpM, hσ, hp_bound, fun y' hy' => ?_⟩
  have h0 := origin_zero T _ J q y e p y' hT hV hy'
  obtain ⟨hbound, -, hmem⟩ := queries_ok hH hl
  have key := compare_length L (by positivity) (fun x hx => (hbound x hx).2) W y' h0 (hmatch y' hy')
  have hheight := normalized_height T _ J q y e hT hJ_pos hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have hrule := ideal_rule L hH hl (by positivity) (by omega) hr
  obtain ⟨-, -, -, hγ_nonneg, hγ, hlen, hfactors⟩ := rule_bounds T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ integerLogHeight (y r.z f.ϖ) / J * f.g ∧ integerLogHeight (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have hdp := hheight r hr f hf
    have h2' := hfactors f hf
    refine ⟨mul_nonneg hdp.1 h2'.1, ?_⟩
    have := mul_le_mul hdp.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨hC_nonneg, hC⟩ := sum_bounds r.pl (fun f => integerLogHeight (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨m₁, m₂, m₃⟩ := hmem r hr
  have ht := transfer_inequality r.pl (fun f => integerLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => rel L.rank (L.ev T true (sourceTest threshold r)) (L.ev T false f.P))
    (fun f => rel L.rank (L.ev T true (sourceTest threshold r)) (L.ev T true (.atom (.atPoint r.z {f.ϖ} r.θ))))
    (fun f => D.length s W y' (sourceTest threshold r) f.P)
    (fun f => D.length s W y' (sourceTest threshold r) (.atom (.atPoint r.z {f.ϖ} r.θ)))
    r.γ (rel L.rank (L.ev T true (sourceTest threshold r)) (L.ev T false (r.K T.o)))
    (D.length s W y' (sourceTest threshold r) (r.K T.o))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    (key _ _ _ _ m₁ m₂) (fun f hf => ⟨key _ _ _ _ m₁ (m₃ f hf).1, key _ _ _ _ m₁ (m₃ f hf).2⟩) hrule
  have he := total_error_le T.k m _ r.γ s.N hk hH.k hH.N_lower hC_nonneg hC hγ_nonneg hγ
  rw [sub_zero]
  exact ht.trans (add_le_add le_rfl he)

-- Project 11 · P.M24522 · lines 327–331
theorem selection_from_sizes (ranks : RankSelection A R) :
    SelectionFromSizes (CertifiedSizes A) D := by
  intro T threshold s m Q J t cert large positive depth power hyp hl hJ tol
  obtain ⟨S, num, scale, sizes⟩ := cert
  have pre : Preconditions S (growthParameter T.n) (growthParameter T.n * 530) J t
      (100 * m ^ 3) := ⟨num, scale, large, positive, depth, power, sizes⟩
  have ok := queries_ok hyp hl
  exact raw_selection hyp hl hJ (ranks pre hyp tol (fun x hx => (ok.1 x hx).1) ok.2.1)

-- Project 11 · P.M35315 · lines 34–41
theorem raw_rule_estimate_of_levels (hc : A.heightBound 2000) (supply : ArithmeticSupply A)
    (degree_nn : ∀ {y}, A.regular y → 0 ≤ A.degree y)
    (sample : Sampling A) (lift : LevelLiftEstimate A)
    (model : Exchange.LevelRealization A) (ranks : RankSelection A R) :
    RawRuleEstimate D explicitGrowth :=
  explicit_raw_rule_estimate (CertifiedSizes A)
    (Exchange.size_construction_of_levels hc supply degree_nn sample lift model)
    (selection_from_sizes ranks)

end Selection

end RationalAbcReading.Preliminary
