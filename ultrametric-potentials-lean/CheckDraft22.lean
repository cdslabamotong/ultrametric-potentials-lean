import SectionSeven
open UltrametricPotentials
example : Theorem11 := theorem11
example : Theorem11 :=
  Hull.theorem11_iff_collinear_hull.mpr Collinear.task_E7
#print axioms UltrametricPotentials.theorem11
open UltrametricPotentials.Network
example {n : Nat} (hn : 2 <= n) (p : Sites n) (hp : Function.Injective p) :
  Real.sqrt 3 / 2 * M p <= S p := gilbert_pollak hn p hp
#check UltrametricPotentials.Network.explicit_bound
#print axioms UltrametricPotentials.Network.gilbert_pollak
#print axioms UltrametricPotentials.Network.steiner_ratio
#print axioms UltrametricPotentials.Network.explicit_bound
