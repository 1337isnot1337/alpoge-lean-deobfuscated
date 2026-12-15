/- Reading edition
Defines validity conditions for encoded candidates, constructs computable lists covering
bounded certificates, and gives a computable choice of primitive roots of unity.
-/

import P.Periods.C.ComputableProjectiveCorrespondenceTests

namespace PeriodLatticeRealization

open ComputableFormRepresentationBound AbelianVarietyGalois Computable2.tailComplementSum IntermediateField

variable [Primcodable AlgNumbers]

attribute [local irreducible] ThetaCertificate.HasCorrespondence in
theorem computable_recovered_pair_predicate [ComputableArith] : ComputablePred fun x : ((AlgNumbers × ℕ × ℕ) × ℕ) × EquationEncoding × EquationEncoding =>
    (decodeCertificate x.1.2 x.2.1).HasCorrespondence (decodeCertificate x.1.2 ((x.2.1.1.1, x.2.2.1.2), x.2.2.2)) ℚ⟮x.1.1.1⟯ x.1.1.2.1 x.1.1.2.2 :=
  have x : Computable fun x : ((AlgNumbers × ℕ × ℕ) × ℕ) × EquationEncoding × EquationEncoding => x.2.1 := toPaired .snd
  have y : Computable fun x : ((AlgNumbers × ℕ × ℕ) × ℕ) × EquationEncoding × EquationEncoding => x.2.2 := snd .snd
  (computable_pred_correspondence (C := fun x => x.2.1.2.1.1) (C' := fun x => x.2.2.2.1.1) (W := fun x => x.2.1.2.1.2.1)
    (W' := fun x => x.2.2.2.1.2.1) (F := fun x => x.2.1.2.2.2.2) (F' := fun x => x.2.2.2.2.2.2)
    (ν := fun x => x.2.1.2.1.2.2) (ν' := fun x => x.2.2.2.1.2.2) (snd .fst) (toPaired (toPaired x)) (snd (toPaired x)) (snd (toPaired y))
    (toPaired (snd (toPaired .fst))) (snd (snd (toPaired .fst))) (toPaired (toPaired .fst)) (toPaired (snd (snd x))) (toPaired (snd (snd y)))
    (toPaired (snd (snd (snd x)))) (toPaired (snd (snd (snd y))))).of_eq fun _ => Iff.rfl

structure IsValidSearchCandidate (α δ ζ : AlgNumbers) (n g k q R : ℕ) (x : EquationEncoding) : Prop where
  exponent : x.1.1 = k
  length : x.2.2.2.1.length = x.1.2
  valid : (decodeCertificate g x).IsValidCertificate2 ℚ⟮α⟯ n
  two : (decodeCertificate g x).GoodReductionAwayFrom ℚ⟮α⟯ (2 * δ)
  three : (decodeCertificate g x).ThreeTorsionConditions ℚ⟮α⟯ (3 * δ)
  hCertificate2 : (decodeCertificate g x).TableCompatibility2 ζ q R

theorem exists_computable_certificate_list (c : fieldOpsComputable) (D : ComputableCertificatePredicates) :
    ∃ L : (((AlgNumbers × AlgNumbers) × ℕ) × ℕ × ℕ) × ℕ × AlgNumbers × ℕ × ℕ → List EquationEncoding, Computable L ∧ ∀ α δ n g H k ζ q R,
      (∀ x ∈ L ((((α, δ), n), g, H), k, ζ, q, R), IsValidSearchCandidate α δ ζ n g k q R x) ∧
      ∀ m (c : ThetaCertificate g k m), c.IsValidCertificate2 ℚ⟮α⟯ n → c.GoodReductionAwayFrom ℚ⟮α⟯ (2 * δ) → c.ThreeTorsionConditions ℚ⟮α⟯ (3 * δ) → c.TableCompatibility2 ζ q R →
        c.Small2 H → ∃ y, ((k, m), y) ∈ L ((((α, δ), n), g, H), k, ζ, q, R) ∧ decodeCertificate g ((k, m), y) = c := by
  classical
  have : ComputableArith := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := Computable2.GaloisConjugacy.exists_computable_bounded_root_enum
  have π : Computable fun x : (((AlgNumbers × AlgNumbers) × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := toPaired (snd .fst)
  have T := pow (mul (mul (const 16) (toPaired .snd)) (computable_certificate_denominator π (toPaired .snd))) π
  have H := computable_list_range4 (add (snd (Computable.snd (α := (AlgNumbers × AlgNumbers) × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := computable_list_flatMap (computable_list_product H (computable_list_product H H)) (computable_certificate_candidates π
    (toPaired .snd) (toPaired (snd .snd)) (snd (snd .snd)) (mul T T) (computable_relation_degree π (toPaired .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : (((AlgNumbers × AlgNumbers) × ℕ) × ℕ × ℕ) × EquationEncoding => x.2.2 := snd .snd
  have v : ComputablePred fun x : (((AlgNumbers × AlgNumbers) × ℕ) × ℕ × ℕ) × EquationEncoding =>
      (decodeCertificate x.1.2.1 x.2).IsValidCertificate2 ℚ⟮x.1.1.1.1⟯ x.1.1.2 :=
    computablePred_standard_certificate D (toPaired (snd .fst)) (toPaired (toPaired .snd)) (snd (toPaired .snd)) (snd (toPaired .fst)) (toPaired (toPaired x))
      (toPaired (snd (toPaired x))) (toPaired (snd x)) (snd (snd (snd x))) (snd (snd (toPaired x))) (toPaired (snd (snd x)))
        (toPaired (toPaired (toPaired .fst)))
  have w : ComputablePred fun x : (((AlgNumbers × AlgNumbers) × ℕ) × ℕ × ℕ) × EquationEncoding =>
      (decodeCertificate x.1.2.1 x.2).GoodReductionAwayFrom ℚ⟮x.1.1.1.1⟯ (2 * x.1.1.1.2) :=
    computablePred_good_reduction_away (toPaired (snd .fst)) (computable_mul9 (const 2) (snd (toPaired (toPaired .fst)))) (toPaired (toPaired .snd)) (snd (toPaired .snd))
      (toPaired (toPaired (toPaired .fst))) (toPaired (toPaired x)) (toPaired (snd x)) (snd (snd (toPaired x)))
  have u : ComputablePred fun x : (((AlgNumbers × AlgNumbers) × ℕ) × ℕ × ℕ) × EquationEncoding =>
      (decodeCertificate x.1.2.1 x.2).ThreeTorsionConditions ℚ⟮x.1.1.1.1⟯ (3 * x.1.1.1.2) :=
    computablePred_three_torsion (toPaired (snd .fst)) (computable_mul9 (const 3) (snd (toPaired (toPaired .fst)))) (toPaired (snd (toPaired x)))
      (toPaired (toPaired .snd)) (snd (toPaired .snd)) (toPaired (toPaired (toPaired .fst))) (toPaired (toPaired x)) (toPaired (snd x))
  have L' := computable_list_filter L (pred_and (pred_and v (pred_and w u)) (pred_eq (list_length2 (toPaired (snd (snd x)))) (snd (toPaired .snd))))
  have y : Computable fun x : ((((AlgNumbers × AlgNumbers) × ℕ) × ℕ × ℕ) × ℕ × AlgNumbers × ℕ × ℕ) × EquationEncoding => x.1.2.2 := snd (snd .fst)
  have f : ComputablePred fun x : ((((AlgNumbers × AlgNumbers) × ℕ) × ℕ × ℕ) × ℕ × AlgNumbers × ℕ × ℕ) × EquationEncoding => x.2.1.1 ≠ 0 ∧
      (decodeCertificate x.1.1.2.1 x.2).TableCompatibility2 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 :=
    computablePred_certificate_vanishing (toPaired (snd (toPaired .fst))) (toPaired (toPaired .snd)) (toPaired (snd y)) (snd (snd y)) (toPaired y)
      (toPaired (toPaired (snd .snd))) (toPaired (snd (toPaired (snd .snd))))
  refine ⟨_, computable_list_filter (L'.comp .fst) (pred_and f (pred_eq (toPaired (toPaired .snd)) (toPaired (snd .fst)))),
    fun α δ n g H k ζ q R => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun y ⟨⟨_, ⟨v, w, u⟩, l⟩, f, e⟩ => ⟨e, l, v, w, u, f.2⟩, fun m c v w u f o => ?_⟩
  obtain ⟨y, p, rfl⟩ := mem_search_list v fun z q => (s H z).2 (o.2 z q)
  have l := (Computable2.ComputableAlg.mem_listsOfLength_iff.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
    (List.mem_product.1 p).2).2).2).1).1
  have := o.1
  exact ⟨_, ⟨⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩,
    ⟨v, w, u⟩, l⟩, ⟨v.ne_zero, f⟩, trivial⟩, rfl⟩

theorem exists_computable_primitive_roots (c : fieldOpsComputable) :
    ∃ Z : ℕ → AlgNumbers, Computable Z ∧ ∀ N, N ≠ 0 → IsPrimitiveRoot (Z N) N := by
  have : ComputableArith := ⟨c.1, c.2⟩
  obtain ⟨Z, hZSpec, z⟩ := exists_computable_choice (r := fun (N : ℕ) (ζ : AlgNumbers) => ζ ^ N = 1 ∧ ∀ l ∈ List.range N, 0 < l → ¬ ζ ^ l = 1)
    (pred_and (pred_eq (computable_pow7 .snd .fst) (const 1)) (pred_forall_mem_list (r := fun (x : ℕ × AlgNumbers) l => 0 < l → ¬ x.2 ^ l = 1)
      (pred_imp (pred_nat_lt (const 0) .snd) (pred_eq (computable_pow7 (snd .fst) .snd) (const 1)).not) (computable_list_range4 .fst))) fun N => by
    rcases eq_or_ne N 0 with rfl | o
    · exact ⟨1, pow_zero _, by simp⟩
    have := NeZero.mk o
    obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AlgNumbers N
    exact ⟨ζ, h.pow_eq_one, fun l m p => h.pow_ne_one_of_pos_of_lt p.ne' (List.mem_range.1 m)⟩
  exact ⟨Z, hZSpec, fun N o => .mk_of_lt _ o.bot_lt (z N).1 fun l p m => (z N).2 l (List.mem_range.2 m) p⟩

end PeriodLatticeRealization
