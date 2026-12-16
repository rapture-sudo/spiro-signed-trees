import Spiro

/-!
Check the principal statements and the axioms used by their proofs.
-/
open Spiro

#print Spiro.target
#print Spiro.IsDoubleStar
#print Spiro.Paths.wiener
#print Spiro.Graph.Code
#print Spiro.Graph.HasIndex
#check Spiro.spiro_upper
#check Spiro.sharp_maximum
#check Spiro.sharp_upper
#check Spiro.equality_iff
#check Spiro.Graph.spiro_upper
#check Spiro.Graph.sharp

#print axioms Spiro.spiro_upper
#print axioms Spiro.sharp_maximum
#print axioms Spiro.sharp_upper
#print axioms Spiro.balanced_value
#print axioms Spiro.equality_iff
#print axioms Spiro.Graph.spiro_upper
#print axioms Spiro.Graph.sharp
#print axioms Spiro.Graph.HasIndex.unique
#print axioms Spiro.Graph.represent
#print axioms Spiro.Graph.code_connected
#print axioms Spiro.Graph.code_acyclic
#print axioms Spiro.Isomorphic.Wstar_eq
#print axioms Spiro.Paths.vertices_complete
#print axioms Spiro.Paths.vertices_nodup
#print axioms Spiro.Paths.vertices_length
#print axioms Spiro.Paths.cost_eq_pairs
#print axioms Spiro.Paths.of_to
#print axioms Spiro.Paths.to_of
#print axioms Spiro.Paths.Wstar_edge_minimum
#print axioms Spiro.Paths.twice_wiener
#print axioms Spiro.Paths.dist_trail
#print axioms Spiro.Paths.endpoints_unique
#print axioms Spiro.Paths.edge_of_adj
#print axioms Spiro.route_trail
#print axioms Spiro.Walk.eq_route
#print axioms Spiro.balanced_star_minimum
#print axioms Spiro.upper_witness
#print axioms Spiro.rooted
#print axioms Spiro.cut_signing
#print axioms Spiro.cases_complete

-- Small numerical smoke tests on all signings of the given tree.
#eval Wstar (doubleStar 4 4)
#eval Wstar (star 9)
#eval (List.range 9).map (fun j => Wstar (balanced (5+j)))
