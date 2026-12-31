import Dyadic.Compile
import Dyadic.Recursion
import Dyadic.Size
import Sequential.Recursion
import Sequential.Size
import Sequential.Compile
import OneBit

set_option autoImplicit false

namespace PolyPIR

theorem polylogPIR : PolylogPIR :=
  Fast.compile Fast.retrieval Fast.sizes Fast.query_perm

theorem polynomialPIR : PolynomialPIR :=
  compile retrieval sizes query_perm

end PolyPIR

namespace OneBitPIR

theorem polynomialPIR : PolynomialPIR :=
  transfer PolyPIR.polynomialPIR

end OneBitPIR
