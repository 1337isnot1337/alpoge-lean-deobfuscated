/- Reading edition
Defines signed monomial encodings, Boolean checks for polynomial and chart certificates,
and statements about correctness, primitive recursiveness and computability of certificate
search bounds. Warning: `SignedPolynomialCode` is the signed polynomial encoding, not a search
procedure, and `bounded_coordinate_chart` checks chart shape and allowed variables, not a
bound.
-/

module
public import Mathlib

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2
open Encodable

abbrev SignedPolynomialCode : Type := List (Bool × List ℕ)

namespace SignedPolynomialCode
def val {R : Type} [CommRing R] (x : ℕ → R) (p : SignedPolynomialCode) : R :=
  (p.map fun m => (if m.1 then -1 else 1) * (m.2.map x).prod).sum
def sub2 (p q : SignedPolynomialCode) : SignedPolynomialCode := p ++ q.map fun m => (!m.1, m.2)
def mul (p q : SignedPolynomialCode) : SignedPolynomialCode := p.flatMap fun m => q.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2)
def partialDerivative (l : ℕ) (p : SignedPolynomialCode) : SignedPolynomialCode := p.flatMap fun m =>
    List.replicate (m.2.count l) (m.1, m.2.erase l)
def dotProduct2 (p q : List SignedPolynomialCode) : SignedPolynomialCode := (List.zipWith mul p q).flatten
def isZero2 (p : SignedPolynomialCode) : Bool := p.all fun m =>
  p.countP (fun m' => m'.1 && m'.2.isPerm m.2) == p.countP fun m' => !m'.1 && m'.2.isPerm m.2
def usesAllowedVariables (a : ℕ) (L : List ℕ) (p : SignedPolynomialCode) : Bool := p.all fun m => m.2.all fun i => i < a || L.contains i
def isNonzeroBelow (a : ℕ) (p : SignedPolynomialCode) : Bool := p.usesAllowedVariables a [] && !p.isZero2
def monicPolynomial (N : ℕ) (w : List SignedPolynomialCode) : SignedPolynomialCode := (false, List.replicate w.length N) ::
  w.zipIdx.flatMap fun c => c.1.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate c.2 N)
end SignedPolynomialCode

abbrev ChartCertificate : Type := List ℕ × List ℕ × List SignedPolynomialCode × List (List SignedPolynomialCode) × List (ℕ × ℕ × ℕ)

namespace ChartCertificate
variable (C : ChartCertificate)
def coneGenerators : List ℕ := C.1 ++ C.2.1
def bounded_coordinate_chart (a N : ℕ) : Bool := C.1.length + a == N && C.2.2.1.length == C.2.1.length &&
  C.2.2.2.1.length == C.2.1.length && C.2.2.2.2.length == N + 1 && C.coneGenerators.all (fun i =>
      N < i && C.coneGenerators.count i == 1) &&
  C.2.2.1.all (SignedPolynomialCode.usesAllowedVariables a C.coneGenerators) && C.2.2.2.1.all (fun c =>
      c.all (SignedPolynomialCode.usesAllowedVariables a C.coneGenerators)) &&
  C.2.2.2.2.all fun t => C.coneGenerators.contains t.1 && C.coneGenerators.contains t.2.1 && C.coneGenerators.contains t.2.2
def constraints : List SignedPolynomialCode := C.coneGenerators.map (fun i => [(false, [i, i + 1]), (true, [])]) ++ C.2.2.1 ++
  (C.2.2.1.zipIdx.flatMap fun r => C.2.2.2.1.zipIdx.map fun c =>
    (SignedPolynomialCode.dotProduct2 (C.2.1.map fun l => r.1.partialDerivative l) c.1).sub2 (if r.2 = c.2 then [(false, [])] else [])) ++
  C.2.2.2.2.zipIdx.map fun t => [(false, [t.1.2.1, t.2]), (true, [t.1.1]), (false, [t.1.2.2])]
end ChartCertificate

abbrev FactorAtlasCertificate : Type := SignedPolynomialCode × List (SignedPolynomialCode × SignedPolynomialCode) × List
    ChartCertificate × List (SignedPolynomialCode × SignedPolynomialCode) × List (SignedPolynomialCode × List SignedPolynomialCode)

namespace FactorAtlasCertificate
variable (P : FactorAtlasCertificate)
def equations (N : ℕ) : List SignedPolynomialCode := P.1 :: P.2.1.zipIdx.map fun d => (d.1.1.mul [(false, [N + 1 + d.2])]).sub2 d.1.2
def inverseVariableSelections : List (List ℕ) := (P.2.2.1.map fun C => C.coneGenerators.map (· + 1)).sections
def constraints : List SignedPolynomialCode := P.2.2.1.flatMap ChartCertificate.constraints ++ P.2.2.2.1.map fun c => c.1.sub2 c.2
def check (a N : ℕ) : Bool := P.1.usesAllowedVariables (N + 1) [] && P.2.1.all (fun d =>
    d.1.isNonzeroBelow N && d.2.usesAllowedVariables (N + 1) []) &&
  P.2.2.1.all (·.bounded_coordinate_chart a N) && P.2.2.2.1.length == P.inverseVariableSelections.length &&
  (P.2.2.2.1.zip P.inverseVariableSelections).all (fun c =>
      c.1.1.isNonzeroBelow a && c.1.2.usesAllowedVariables a c.2 && c.1.2.all fun m => m.2.any (a ≤ ·)) &&
  P.2.2.2.2.length == P.constraints.length && (P.2.2.2.2.zip P.constraints).all fun q =>
    q.1.1.isNonzeroBelow N && ((q.1.1.mul q.2).sub2 (SignedPolynomialCode.dotProduct2 q.1.2 (P.equations N))).isZero2
end FactorAtlasCertificate

def checkFactorizationAndCharts (i : ℕ × ℕ × List SignedPolynomialCode) (c : List FactorAtlasCertificate) : Bool :=
  ((SignedPolynomialCode.monicPolynomial (i.1 + i.2.1) i.2.2).sub2 (c.foldr (fun P q => P.1.mul q) [(false, [])])).isZero2 &&
    c.all (·.check i.1 (i.1 + i.2.1))
def checkEncodedCertificate (i c : ℕ) : Bool :=
  (decode i : Option (ℕ × ℕ × List SignedPolynomialCode)).all fun i => (decode₂ (List FactorAtlasCertificate) c).any (checkFactorizationAndCharts i)
def CertificateSearchTotal : Prop := ∀ i, ∃ c, checkEncodedCertificate i c = true
def certificateSearchBound (h : CertificateSearchTotal) (g : ℕ) : ℕ := ∑ i ∈ Finset.range (g + 1), Nat.find (h i)

def SignedPolynomialCorrectness : Prop := ∀ p q : SignedPolynomialCode, let ev := SignedPolynomialCode.val (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ)
  ev (p ++ q) = ev p + ev q ∧ ev (p.sub2 q) = ev p - ev q ∧ ev (p.mul q) = ev p * ev q ∧
    (∀ l, ev (p.partialDerivative l) = MvPolynomial.pderiv l (ev p)) ∧ (p.isZero2 = true ↔ ev p = 0) ∧
    (∀ (R : Type) [CommRing R] (x : ℕ → R), p.val x = MvPolynomial.aeval x (ev p)) ∧
    ∀ f : MvPolynomial ℕ ℤ, ∃ r : SignedPolynomialCode, ev r = f ∧ r.length = ∑ m ∈ f.support, (f.coeff m).natAbs ∧
      ∀ m ∈ r, (m.2 : Multiset ℕ).toFinsupp ∈ f.support
def CertificateCheckPrimrec : Prop := Primrec₂ checkEncodedCertificate
def CertificateBoundComputability : Prop := CertificateCheckPrimrec → ∀ h, Computable (certificateSearchBound h)

end ArithmeticCore.V.SchemeSetting2
