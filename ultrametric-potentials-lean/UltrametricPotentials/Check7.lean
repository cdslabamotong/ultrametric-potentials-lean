import SectionSeven

open UltrametricPotentials UltrametricPotentials.Network

example {n : ℕ} (hn : 2 ≤ n) (p : Sites n) (hp : Function.Injective p) :
    Real.sqrt 3 / 2 * M p ≤ S p := gilbert_pollak hn p hp

#check UltrametricPotentials.Network.explicit_bound
#check UltrametricPotentials.Network.steiner_ratio
#print axioms UltrametricPotentials.Network.explicit_bound
#print axioms UltrametricPotentials.Network.steiner_ratio
