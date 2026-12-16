/- Reading edition
Proves that both the standard-certificate predicate and the polynomial-system predicate on
complex sequences are complement-closed computably definable, and packages both results
from the computable polynomial, relation, and function closure structures.
-/

import P.Arithmetic.D.DefinableCertificateEvaluations

noncomputable section

namespace ArithmeticCore.SearchHeights2

open V.SchemeSetting2

namespace CertificateDefinabilityStep

theorem bidefinable_poly_system_pred (cl : PolyFamilyClosure) (dl : DiophantineRelationClosure) (hDefClosure : DefinableFunctionClosure) :
    IsDecidableDiophantine fun (a : (ℕ × List ℕ) × List SignedPolynomialCode) η => HasCoordinateRelations a.1.1 a.1.2 a.2 η := by
  have hPrimProj : Primrec fun p : ((ℕ × List ℕ) × List SignedPolynomialCode) × ℕ => p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hmem : PrimrecPred fun p : ((ℕ × List ℕ) × List SignedPolynomialCode) × ℕ => p.2 ∈ p.1.1.2 :=
    (PrimrecRel.comp Primrec.nat_lt (Primrec.list_idxOf.comp Primrec.snd hPrimProj) (Primrec.list_length.comp hPrimProj)).of_eq
      fun _ => List.idxOf_lt_length_iff
  have hQ : Primrec fun p : ((ℕ × List ℕ) × List SignedPolynomialCode) × ℕ => p.1.2.getD p.2 [] :=
    (Primrec.list_getD []).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hs := definable_search_relation cl hDefClosure hQ (hDefClosure.var Computable.snd) (interp_representativeOrZero hDefClosure hPrimProj)
  exact definable_pred_congr (hDefClosure.below (hDefClosure.or (definable_pred_of_primrec_pred dl hmem) hs)
    (Primrec.fst.comp Primrec.fst).to_comp).1 fun _ _ => Iff.rfl

theorem bidefinable_certificate_standard (cl : PolyFamilyClosure) (dl : DiophantineRelationClosure) (hDefClosure : DefinableFunctionClosure) :
    IsDecidableDiophantine fun (a : CertificateData) η => a.2.IsValidCertificate a.1.1 a.1.2 η := by
  have hlen : Primrec fun a : CertificateData => a.2.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have c1 : IsDecidableDiophantine fun (a : CertificateData) x => a.2.1.val (selectCoordinates a.1.2 x) ≠ 0 :=
    definable_pred_congr (hDefClosure.not (hDefClosure.eq (definable_cert_head_val hDefClosure) (hDefClosure.int (Computable.const 0)))) fun _ _ => by simp
  have c2 : IsDecidableDiophantine fun (a : CertificateData) x => a.2.coord2 a.1.1 a.1.2 x 0 = 1 :=
    definable_pred_congr (hDefClosure.eq (definable_fun_comp_primrec hDefClosure (definable_cert_coord hDefClosure) (Primrec.id.pair (Primrec.const 0)))
      (hDefClosure.int (Computable.const 1))) fun _ _ => by simp
  have hDefLen : IsDecidableDiophantine fun (a : CertificateData) (_ : ℕ → ℂ) => a.2.2.2.1.length = a.2.2.1.length :=
    definable_pred_of_primrec_pred dl (PrimrecRel.comp Primrec.eq
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) hlen)
  have hDefCoordNonzero : IsDecidableDiophantine fun (a : CertificateData) x => ∀ j < a.2.2.1.length, a.2.coord2 a.1.1 a.1.2 x j ≠ 0 ∧
      IsSimpleRootRelation (a.2.2.2.1.getD j []) (a.2.coord2 a.1.1 a.1.2 x j) (selectCoordinates a.1.2 x) := by
    have r1 : IsDecidableDiophantine fun (p : CertificateData × ℕ) x => p.1.2.coord2 p.1.1.1 p.1.1.2 x p.2 ≠ 0 :=
      definable_pred_congr (hDefClosure.not (hDefClosure.eq (definable_cert_coord hDefClosure) (hDefClosure.int (Computable.const 0)))) fun _ _ => by simp
    have hQ : Primrec fun p : CertificateData × ℕ => p.1.2.2.2.1.getD p.2 [] :=
      (Primrec.list_getD []).comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) Primrec.snd
    have r2 : IsDecidableDiophantine fun (p : CertificateData × ℕ) x =>
        IsSimpleRootRelation (p.1.2.2.2.1.getD p.2 []) (p.1.2.coord2 p.1.1.1 p.1.1.2 x p.2) (selectCoordinates p.1.1.2 x) :=
      definable_search_relation cl hDefClosure hQ (definable_cert_coord hDefClosure)
        (definable_fun_comp_primrec hDefClosure (definable_cert_select_coords hDefClosure) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    exact (hDefClosure.below (hDefClosure.and r1 r2) hlen.to_comp).1
  have hDefCover : IsDecidableDiophantine fun (a : CertificateData) x =>
      ∀ i < a.1.1, x i = 0 ∨ ∃ j < a.2.2.1.length, x i = a.2.coord2 a.1.1 a.1.2 x j := by
    have s : IsDecidableDiophantine fun (q : (CertificateData × ℕ) × ℕ) x => x q.1.2 = q.1.1.2.coord2 q.1.1.1.1 q.1.1.1.2 x q.2 :=
      hDefClosure.eq (hDefClosure.var (Primrec.snd.comp Primrec.fst).to_comp)
        (definable_fun_comp_primrec hDefClosure (definable_cert_coord hDefClosure) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    have z : IsDecidableDiophantine fun (p : CertificateData × ℕ) x => x p.2 = 0 :=
      definable_pred_congr (hDefClosure.eq (hDefClosure.var Computable.snd) (hDefClosure.int (Computable.const 0))) fun _ _ => by simp
    exact (hDefClosure.below (hDefClosure.or z (hDefClosure.below s (hlen.comp Primrec.fst).to_comp).2) primrec_cert_dim.to_comp).1
  have hDefLogDeriv : IsDecidableDiophantine fun (a : CertificateData) x => ∀ l < a.1.2.length, IsSimpleRootRelation (a.2.2.2.2.2.2.1.getD l [])
      (selectCoordinates a.1.2 x l) (selectCoordinates (List.range a.1.2.length) fun i =>
        a.2.tripleForm a.1.1 a.1.2 x (i + 1) / a.2.tripleForm a.1.1 a.1.2 x 0) := by
    have hQ : Primrec fun p : CertificateData × ℕ => p.1.2.2.2.2.2.2.1.getD p.2 [] :=
      (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))) Primrec.snd
    have hψ : HasDefinableGraph fun (q : (CertificateData × ℕ) × ℕ) x =>
        q.1.1.2.tripleForm q.1.1.1.1 q.1.1.1.2 x (q.2 + 1) / q.1.1.2.tripleForm q.1.1.1.1 q.1.1.1.2 x 0 :=
      hDefClosure.div (definable_fun_comp_primrec hDefClosure (definable_cert_triple_form hDefClosure) ((Primrec.fst.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))
        (definable_fun_comp_primrec hDefClosure (definable_cert_triple_form hDefClosure) ((Primrec.fst.comp Primrec.fst).pair (Primrec.const 0)))
    have hpk := hDefClosure.pick (T := fun p : CertificateData × ℕ => List.range p.1.1.2.length)
      (Primrec.list_range.comp (Primrec.list_length.comp (primrec_cert_indices.comp Primrec.fst))).to_comp hψ
    exact (hDefClosure.below (definable_search_relation cl hDefClosure hQ (definable_cert_select_coords hDefClosure) hpk)
      (Primrec.list_length.comp primrec_cert_indices).to_comp).1
  have hPrimLast : Primrec fun ν : (CertificateData × ℕ) × ℕ => ν.1.1.2.2.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))))
  have he : Primrec fun ν : (CertificateData × ℕ) × ℕ => (ν.1.1.2.2.2.2.2.2.2.getD ν.1.2 []).getD ν.2 (0, []) :=
    (Primrec.list_getD (0, [])).comp ((Primrec.list_getD []).comp hPrimLast (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hL : HasDefinableGraph fun (ν : (CertificateData × ℕ) × ℕ) (_ : ℕ → ℂ) =>
      (((ν.1.1.2.2.2.2.2.2.2.getD ν.1.2 []).getD ν.2 (0, [])).1 : ℂ) + 1 :=
    interp_congr (interp_natCast hDefClosure (Primrec.succ.comp (Primrec.fst.comp he))) fun _ _ => by simp
  have ha : Primrec fun z : (((CertificateData × ℕ) × ℕ) × (SignedPolynomialCode × List (List ℕ))) × ℕ => z.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec fun z : (((CertificateData × ℕ) × ℕ) × (SignedPolynomialCode × List (List ℕ))) × ℕ => z.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hValComp := hDefClosure.val (Primrec.fst.comp (Primrec.snd (α := (CertificateData × ℕ) × ℕ) (β := SignedPolynomialCode × List (List ℕ)))).to_comp
    (hDefClosure.div (definable_fun_comp_primrec hDefClosure (definable_cert_coord hDefClosure) (ha.pair Primrec.snd)) (definable_fun_comp_primrec hDefClosure (definable_cert_coord hDefClosure) (ha.pair hb)))
  have hrange : Primrec fun w : ((CertificateData × ℕ) × ℕ) × (SignedPolynomialCode × List (List ℕ)) => List.range w.1.1.1.2.2.2.2.1 :=
    Primrec.list_range.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))))
  have hProdComp := hDefClosure.prod (definable_fun_comp_primrec hDefClosure (definable_cert_list_eval cl hDefClosure) (ha.pair (hb.pair ((Primrec.list_getD []).comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))) hrange.to_comp
  have hsum := hDefClosure.sum (hDefClosure.mul hValComp hProdComp) (Primrec.snd.comp he).to_comp
  have hBelowComp := (hDefClosure.below (hDefClosure.below (hDefClosure.eq (hDefClosure.mul hL (definable_fun_comp_primrec hDefClosure (definable_cert_triple_form hDefClosure) Primrec.fst)) hsum)
    (hlen.comp Primrec.fst).to_comp).1 (Primrec.succ.comp (Primrec.list_length.comp primrec_cert_indices)).to_comp).1
  exact definable_pred_congr (hDefClosure.and c1 (hDefClosure.and c2 (hDefClosure.and hDefLen (hDefClosure.and hDefCoordNonzero (hDefClosure.and hDefCover (hDefClosure.and hDefLogDeriv hBelowComp))))))
    fun _ _ => Iff.rfl

end CertificateDefinabilityStep

theorem bidefinable_certificate_package : CertificateDefinabilityStep := fun cl dl hDefClosure =>
  ⟨CertificateDefinabilityStep.bidefinable_certificate_standard cl dl hDefClosure, CertificateDefinabilityStep.bidefinable_poly_system_pred cl dl hDefClosure⟩

end ArithmeticCore.SearchHeights2
