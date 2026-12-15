/- Reading edition
Assembles the search specification statement by packaging the projection, slot
restriction, and positivity components established for the Diophantine slot-index encoding
into a single structure for every input.
-/

import P.Vojta.S.SlotIndexDiophantineEncoding
import P.Vojta.S.SearchCertificateDiophantine
namespace ArithmeticCore.Vojta

theorem search_spec_holds : searchSpecStatement := fun T C =>
  { proj := SlotIndexDiophantine.diophantine_proj T
    recursive := (SlotIndexDiophantine.decidable_weightClassCompression T).1
    pos := SlotIndexDiophantine.slot_index_diophantine T
    neg := SlotIndexDiophantine.diophantine_proj_certificate T
    searchSpec := SlotIndexDiophantine.search_certificate_diophantine T C }

end ArithmeticCore.Vojta
