module

public import Commutators.Cuntz

@[expose] public section

namespace Commutators.Trade
variable {R : Type*} [Ring R] [StarRing R]

def diag (u v X Y : R) : R := u * X * star u + v * Y * star v
def flip (u v : R) : R := u * star v + v * star u
def three (u v X Y Z : R) : R := diag u v (diag u v X Y) Z
def exchange (a b c p q : R) : R :=
  a * star a + b * (1 - p * q) * star b + b * p * star c + c * q * star b

end Commutators.Trade
