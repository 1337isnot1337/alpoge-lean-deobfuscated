/- Reading edition
Combines finite graphs for selected charts with the original atlas vertices, attaching
chart ports to matching directions to construct a connected labeled graph.
-/

import P.Arithmetic.C.ChartGraphsFromAdjacentRadiusStars

noncomputable section
namespace ArithmeticCore.PadicCubicGrowth
open ArithmeticCore.ValuationComplexes Classical
namespace RadiusTransitions

theorem nonempty_chart_graph_of_flow {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (_hF : RegularDerivationWithConstantKernel D) (base : Set F) (T : A.I × PadicAlgCl p → Set F) (hb : base.Finite)
    (hT : ∀ s, (T s).Finite) (j : A.I) : Nonempty (ChartPiece A base T j) :=
  nonempty_chart_graph A base T hb hT j

section mainHeightStatement
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : SquareStepRayCover l D}
  {base : Set F} {T : A.I × PadicAlgCl p → Set F} {J : Set A.I}

abbrev GluedVertex (P : ∀ j : J, ChartPiece A base T j) : Type := A.V ⊕ Σ j : J, (P j).V

def gluedSquareStep (P : ∀ j : J, ChartPiece A base T j) : GluedVertex P → DirectionalValuationSystem p (PadicAlgCl p) F D
  | Sum.inl x => A.S x
  | Sum.inr y => (P y.1).S y.2

abbrev GluedDirection (P : ∀ j : J, ChartPiece A base T j) : Type := Σ v : GluedVertex P, (gluedSquareStep P v).Dir

def atlasDirection (P : ∀ j : J, ChartPiece A base T j) (e : Σ x, (A.S x).Dir) : GluedDirection P := ⟨Sum.inl e.1, e.2⟩

def pieceDirection (P : ∀ j : J, ChartPiece A base T j) (j : J) (e : Σ y, ((P j).S y).Dir) : GluedDirection P :=
  ⟨Sum.inr ⟨j, e.1⟩, e.2⟩

def gluedSource (P : ∀ j : J, ChartPiece A base T j) : GluedDirection P → A.I × PadicAlgCl p
  | ⟨Sum.inl x, d⟩ => ((A.mkLabeled ⟨x, d⟩).1, 0)
  | ⟨Sum.inr y, d⟩ => (P y.1).src ⟨y.2, d⟩

def gluedEdge (P : ∀ j : J, ChartPiece A base T j) (e e' : GluedDirection P) : Prop :=
  (∃ j a b, (P j).Edge a b ∧ e = pieceDirection P j a ∧ e' = pieceDirection P j b) ∨
  ∃ j x b, A.mkLabeled x = (j.1, b) ∧ ((e = atlasDirection P x ∧ e' = pieceDirection P j ((P j).port b)) ∨
    (e = pieceDirection P j ((P j).port b) ∧ e' = atlasDirection P x))

def gluedCore (P : ∀ j : J, ChartPiece A base T j) : GluedVertex P → Prop
  | Sum.inl _ => True
  | Sum.inr y => (P y.1).core y.2

def gluedDirectionPair (P : ∀ j : J, ChartPiece A base T j) : ∀ v : GluedVertex P, Bool → (gluedSquareStep P v).Dir
  | Sum.inl x, b => (A.two x).choose b
  | Sum.inr y, b => (P y.1).permutePairing y.2 b

def gluedUp (P : ∀ j : J, ChartPiece A base T j) : ∀ v : GluedVertex P, (gluedSquareStep P v).Dir
  | Sum.inl x => (A.two x).choose true
  | Sum.inr y => (P y.1).up y.2

def gluedHeight (P : ∀ j : J, ChartPiece A base T j) (N : ℕ) : GluedVertex P → ℕ
  | Sum.inl _ => N
  | Sum.inr y => (P y.1).height y.2

theorem nonempty_rooted_square_complex_of_pieces (P : ∀ j : J, ChartPiece A base T j) (hIndexJ : J.Finite)
    (hRay : ∀ e : Σ x, (A.S x).Dir, A.IsOddRayValuation ((A.mkLabeled e).1, 0) ((A.S e.1).w e.2) ∧
      A.drop ((A.mkLabeled e).1, 0) ((A.S e.1).w e.2) ≤ if A.c (A.mkLabeled e).1 = 0 then 1 else 0)
    (hres : ∀ e : Σ x, (A.S x).Dir, A.c (A.mkLabeled e).1 ≠ 0 → IsLogDerivativeCompatible (A.S e.1) e.2)
    (hVanish : ∀ e : Σ x, (A.S x).Dir, (A.mkLabeled e).1 ∉ J →
      A.HasOrderControlAwayFromBase base ((A.mkLabeled e).1, 0) ((A.S e.1).w e.2))
    (hSumZero2 : ∀ j, A.c j ≠ 0 → j ∈ J)
    (hTransfer25 : ∀ j a, InOpenDiscOrAnnulus (A.c j) a → (∃ g ∈ base, secondaryOrder ((A.H j).u a g) ≠ 0) → j ∈ J)
    (hZeroTerm : ∀ g h, D (g / h) ≠ 0 → ∃ i a, InOpenDiscOrAnnulus (A.c i) a ∧ 0 < secondaryOrder ((A.H i).u a (g / h)) ∧
      (secondaryOrder ((A.H i).u a g) ≠ 0 ∨ secondaryOrder ((A.H i).u a h) ≠ 0)) :
    Nonempty (RootedSquareComplex A base T) := by
  classical
  have := A.finite
  have : Finite J := hIndexJ.to_subtype
  have : ∀ j : J, Finite (P j).V := fun j => (P j).finite
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ y : Σ j : J, (P j).V, (P y.1).height y.2 < N := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun y : Σ j : J, (P j).V => (P y.1).height y.2).bddAbove
    exact ⟨M + 1, fun y => Nat.lt_succ_of_le (hM ⟨y, rfl⟩)⟩
  have hsym : ∀ e e', gluedEdge P e e' → gluedEdge P e' e := by
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨j, b, a, (P j).symm a b h, rfl, rfl⟩
    · exact Or.inr ⟨j, x, b, hx, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨j, x, b, hx, Or.inl ⟨rfl, rfl⟩⟩
  let R : GluedVertex P → GluedVertex P → Prop := fun y z => ∃ d d', gluedEdge P ⟨y, d⟩ ⟨z, d'⟩
  have hSymm7 : ∀ y z, R y z → R z y := fun y z ⟨d, d', h⟩ => ⟨d', d, hsym _ _ h⟩
  have hRT : ∀ y z, Relation.ReflTransGen R y z → Relation.ReflTransGen R z y := by
    intro y z h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hSymm7 _ _ hbc)).trans ih
  have hHas2 : ∀ (j : J) (y z : (P j).V),
      Relation.ReflTransGen R (Sum.inr ⟨j, y⟩) (Sum.inr ⟨j, z⟩) := by
    intro j y z
    have hl : ∀ y', Relation.ReflTransGen R (Sum.inr ⟨j, ((P j).port true).1⟩) (Sum.inr ⟨j, y'⟩) := by
      intro y'
      exact Relation.ReflTransGen.lift (fun v => (Sum.inr ⟨j, v⟩ : GluedVertex P))
        (fun a b ⟨d, d', h⟩ => ⟨d, d', Or.inl ⟨j, ⟨a, d⟩, ⟨b, d'⟩, h, rfl, rfl⟩⟩) _ _ ((P j).conn y')
    exact (hRT _ _ (hl y)).trans (hl z)
  have hLabel2 : ∀ (x : Σ x, (A.S x).Dir) (j : J) (b : Bool), A.mkLabeled x = (j.1, b) →
      R (Sum.inl x.1) (Sum.inr ⟨j, ((P j).port b).1⟩) :=
    fun x j b hx => ⟨x.2, ((P j).port b).2, Or.inr ⟨j, x, b, hx, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hTrue : ∀ e : Σ x, (A.S x).Dir, A.c (A.mkLabeled e).1 = 0 → (A.mkLabeled e).2 = true := by
    intro e he
    by_contra hNonzero
    exact (A.germ e).1.1 (by simpa using hNonzero) he
  have hReach2 : ∀ x, Relation.ReflTransGen R (Sum.inl A.root) (Sum.inl x) := by
    intro x
    refine Relation.ReflTransGen.lift' (fun v => (Sum.inl v : GluedVertex P)) ?_ _ _ (A.conn x)
    rintro y y' ⟨d, d', hDegreeLe⟩
    by_cases hi : (A.mkLabeled ⟨y, d⟩).1 ∈ J
    · have h1 := hLabel2 ⟨y, d⟩ ⟨_, hi⟩ (A.mkLabeled ⟨y, d⟩).2 rfl
      have h2 := hLabel2 ⟨y', d'⟩ ⟨_, hi⟩ (A.mkLabeled ⟨y', d'⟩).2 (Prod.ext hDegreeLe.symm rfl)
      exact (Relation.ReflTransGen.single h1).trans
        ((hHas2 _ _ _).trans (Relation.ReflTransGen.single (hSymm7 _ _ h2)))
    · have hc : A.c (A.mkLabeled ⟨y, d⟩).1 = 0 := by
        by_contra h
        exact hi (hSumZero2 _ h)
      have hc' : A.c (A.mkLabeled ⟨y', d'⟩).1 = 0 := by rw [← hDegreeLe]; exact hc
      have he : A.mkLabeled ⟨y, d⟩ = A.mkLabeled ⟨y', d'⟩ := Prod.ext hDegreeLe (by rw [hTrue _ hc, hTrue _ hc'])
      have hy : y = y' := congrArg Sigma.fst (A.inj he)
      subst hy
      exact Relation.ReflTransGen.refl
  have hconn : ∀ v : GluedVertex P, Relation.ReflTransGen R (Sum.inl A.root) v := by
    rintro (x | ⟨j, y⟩)
    · exact hReach2 x
    · obtain ⟨e, he⟩ := A.jet_block_map_eq_top j.1 true (fun h => by cases h)
      exact (hReach2 e.1).trans ((Relation.ReflTransGen.single (hLabel2 e j true he)).trans (hHas2 _ _ _))
  refine ⟨{
    V := GluedVertex P
    finite := inferInstance
    root := Sum.inl A.root
    S := gluedSquareStep P
    src := gluedSource P
    upperRay := ?upperRay
    Edge := gluedEdge P
    symm := hsym
    kinds := ?kinds
    edge := ?edge
    conn := hconn
    core := gluedCore P
    up := gluedUp P
    permutePairing := gluedDirectionPair P
    height := gluedHeight P N
    side := ?side
    intersectionValSum := ?intersectionValSum
    full := ?full
    marks := ?marks }⟩
  case upperRay =>
    rintro ⟨x | y, d⟩
    · exact ⟨(hRay ⟨x, d⟩).1, (A.germ ⟨x, d⟩).2,
        (hRay ⟨x, d⟩).2.trans (by split_ifs <;> norm_num)⟩
    · exact (P y.1).upperRay ⟨y.2, d⟩
  case kinds =>
    rintro ⟨x | ⟨j, y⟩, d⟩
    · by_cases hi : (A.mkLabeled ⟨x, d⟩).1 ∈ J
      · exact Or.inl ⟨pieceDirection P ⟨_, hi⟩ ((P ⟨_, hi⟩).port (A.mkLabeled ⟨x, d⟩).2),
          Or.inr ⟨⟨_, hi⟩, ⟨x, d⟩, (A.mkLabeled ⟨x, d⟩).2, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact Or.inr (Or.inl (hVanish ⟨x, d⟩ hi))
    · rcases (P j).kinds ⟨y, d⟩ with ⟨e', heBound2⟩ | ⟨b, hb, he⟩ | hf | hE
      · exact Or.inl ⟨pieceDirection P j e', Or.inl ⟨j, ⟨y, d⟩, e', heBound2, rfl, rfl⟩⟩
      · obtain ⟨e, hae⟩ := A.jet_block_map_eq_top j.1 b hb
        refine Or.inl ⟨atlasDirection P e, Or.inr ⟨j, e, b, hae, Or.inr ⟨?_, rfl⟩⟩⟩
        show pieceDirection P j ⟨y, d⟩ = pieceDirection P j ((P j).port b)
        rw [he]
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inr hE)
  case edge =>
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (P j).edge a b h
    · have hs : gluedSource P (atlasDirection P x) = (j.1, 0) := by
        show ((A.mkLabeled x).1, 0) = _
        rw [hx]
      have hs' : gluedSource P (pieceDirection P j ((P j).port b)) = (j.1, 0) := (P j).srcPort b
      have hg := (A.germ x).1
      rw [hx] at hg
      refine ⟨hs.trans hs'.symm, ?_⟩
      rw [hs]
      exact (P j).link b hg.1 _ hg
    · have hs : gluedSource P (atlasDirection P x) = (j.1, 0) := by
        show ((A.mkLabeled x).1, 0) = _
        rw [hx]
      have hs' : gluedSource P (pieceDirection P j ((P j).port b)) = (j.1, 0) := (P j).srcPort b
      have hg := (A.germ x).1
      rw [hx] at hg
      refine ⟨hs'.trans hs.symm, ?_⟩
      rw [hs']
      exact shared_interval_symm ((P j).link b hg.1 _ hg)
  case side =>
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (P j).side a b h
    · have hg := (A.germ x).1
      rw [hx] at hg
      rcases (P j).portCases b hg.1 with ⟨hnc, hInd2⟩ | ⟨hc, hSelection, -, -, -⟩
      · exact Or.inl ⟨hnc, hInd2, hN ⟨j, ((P j).port b).1⟩⟩
      · have hc' : A.c (A.mkLabeled x).1 ≠ 0 := by rw [hx]; exact hc
        have hd := (hRay x).2
        simp only [hc', ↓reduceIte] at hd
        exact Or.inr (Or.inr ⟨trivial, hSelection, hres x hc', hd, (A.two x.1).choose_spec x.2 hc'⟩)
    · have hg := (A.germ x).1
      rw [hx] at hg
      rcases (P j).portCases b hg.1 with ⟨hnc, hInd2⟩ | ⟨-, hSelection, hr, hd, ht⟩
      · exact Or.inr (Or.inl ⟨hnc, hInd2⟩)
      · have hs' : gluedSource P (pieceDirection P j ((P j).port b)) = (j.1, 0) := (P j).srcPort b
        refine Or.inr (Or.inr ⟨hSelection, trivial, hr, ?_, ht⟩)
        rw [hs']
        exact hd
  case intersectionValSum =>
    rintro (x | ⟨j, y⟩) hx
    · exact absurd trivial hx
    · exact (P j).intersectionValSum y hx
  case full =>
    intro g hg h hh hD
    obtain ⟨i, a, ha, hpos, hOrderCond⟩ := hZeroTerm g h hD
    have hi : i ∈ J := hTransfer25 i a ha (hOrderCond.elim (fun h1 => ⟨g, hg, h1⟩) (fun h1 => ⟨h, hh, h1⟩))
    obtain ⟨x, d, hlt⟩ := (P ⟨i, hi⟩).full g hg h hh a ha hpos
    exact ⟨Sum.inr ⟨⟨i, hi⟩, x⟩, d, hlt⟩
  case marks =>
    intro i a ha hz
    have hi := hTransfer25 i a ha hz
    obtain ⟨e, hs, hE⟩ := (P ⟨i, hi⟩).marks a ha hz
    exact ⟨pieceDirection P ⟨i, hi⟩ e, hs, hE⟩

end mainHeightStatement

theorem labeled_radius_graph_exists : LabeledRadiusGraphExistence := by
  intro p _ F _ _ D l A hF base T hb hT
  classical
  let J : Set A.I := {j | A.c j ≠ 0 ∨ ∃ a, InOpenDiscOrAnnulus (A.c j) a ∧ ∃ g ∈ base, secondaryOrder ((A.H j).u a g) ≠ 0}
  have hP : ∀ j : J, Nonempty (ChartPiece A base T j) := fun j => nonempty_chart_graph_of_flow A hF base T hb hT j
  refine nonempty_rooted_square_complex_of_pieces (J := J) (fun j => Classical.choice (hP j)) (finite_exceptional_charts A base hb)
    (fun e => germ_pairing_and_drop_bound A _ _ _ (A.germ e).1) (fun e hc => rat_restricts_of_param_ne_zero A e hc) ?_
    (fun j h => Or.inl h) (fun j a ha hz => Or.inr ⟨a, ha, hz⟩) (fun g h hD => exists_pos_order_of_deriv_div_ne_zero A hF g h hD)
  intro e he
  have hc : A.c (A.mkLabeled e).1 = 0 := by
    by_contra h
    exact he (Or.inl h)
  have hz : ∀ a, InOpenDiscOrAnnulus (A.c (A.mkLabeled e).1) a → ∀ g ∈ base, secondaryOrder ((A.H (A.mkLabeled e).1).u a g) = 0 := by
    intro a ha g hg
    by_contra h
    exact he (Or.inr ⟨a, ha, g, hg, h⟩)
  have hg := (A.germ e).1
  have hb' : (A.mkLabeled e).2 = true := by
    by_contra hNonzero
    exact hg.1 (by simpa using hNonzero) hc
  rw [hb'] at hg
  exact disc_germ_bound_of_base_order_zero A base _ hc hz _ hg

end RadiusTransitions

theorem RadiusTransitions : LabeledRadiusGraphExistence := by
  exact RadiusTransitions.labeled_radius_graph_exists

end ArithmeticCore.PadicCubicGrowth
