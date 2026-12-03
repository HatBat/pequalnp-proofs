import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_8726_aux

set_option maxRecDepth 100000 in
theorem main :
    let holds := fun (m x : Nat) (r : List Nat) => ((List.range m).foldl (fun a i => a + (r.getD i 0) * (x / 3^i % 3)) 0) % 3 == r.getD m 0; let orig : List (List Nat) := [[0,2,0,2,2],[2,2,1,2,1],[1,2,1,1,2]]; let reduced : List (List Nat) := [[2,0,1,2],[1,1,1,1]]; let xs := List.range 27; xs.all (fun x => ((List.range 3).filter (fun y => orig.all (holds 4 (x+27*y)))).length == (if reduced.all (holds 3 x) then 1 else 0)) = true ∧ xs.filter (fun x => reduced.all (holds 3 x)) = [1,14,24] := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_8726_aux

theorem PEqualNP.Outside.L_lib_8726 :
    let holds := fun (m x : Nat) (r : List Nat) => ((List.range m).foldl (fun a i => a + (r.getD i 0) * (x / 3^i % 3)) 0) % 3 == r.getD m 0; let orig : List (List Nat) := [[0,2,0,2,2],[2,2,1,2,1],[1,2,1,1,2]]; let reduced : List (List Nat) := [[2,0,1,2],[1,1,1,1]]; let xs := List.range 27; xs.all (fun x => ((List.range 3).filter (fun y => orig.all (holds 4 (x+27*y)))).length == (if reduced.all (holds 3 x) then 1 else 0)) = true ∧ xs.filter (fun x => reduced.all (holds 3 x)) = [1,14,24] :=
  PEqualNP.Outside.L_lib_8726_aux.main
