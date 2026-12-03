import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_136011_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

def emb : Fin 6 → Fin 8 := Fin.castLE (by decide)

theorem fan_emb {C : Circuit} (h : FanInTwo C) : FanInTwo (relabel 6 8 emb C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(h g0 hg0).1, by simpa [relGate] using (h g0 hg0).2⟩

theorem nots_emb (gs : List Gate) (o p : ℕ) :
    PEqualNP.NotBracket.notCount ⟨gs.map (relGate 6 8 emb), o⟩ =
      PEqualNP.NotBracket.notCount ⟨gs, p⟩ := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [PEqualNP.NotBracket.notCount, List.map_cons, List.filter_cons, relGate] at ih ⊢
    by_cases hg : g.op = GateOp.not <;> simp [hg, ih]

theorem eval_emb (C : Circuit) (y : Fin 6 → Bool) :
    ((relabel 6 8 emb C).wires (List.ofFn y ++ [false, true])).getD (wmap 6 8 emb C.output) false =
      C.eval (List.ofFn y) := by
  have r : Rel 6 8 emb (List.ofFn y) (List.ofFn y ++ [false, true]) := by
    refine ⟨by simp, by simp, fun w => ?_⟩
    unfold wmap
    split
    · rename_i hw
      have e : ((emb ⟨w, hw⟩ : Fin 8) : ℕ) = w := rfl
      rw [e]
      exact List.getD_append _ _ _ _ (by simpa using hw)
    · rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]
  exact (rel_fold 6 8 emb C.gates _ _ r).2.2 C.output

theorem two_drops (C : Circuit) (fan : FanInTwo C) (a b c d : Fin 6 → Bool)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ea : C.eval (List.ofFn a) = true) (eb : C.eval (List.ofFn b) = false)
    (ec : C.eval (List.ofFn c) = true) (ed : C.eval (List.ofFn d) = false) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h, hm, hb, hs⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (relabel 6 8 emb C) (fan_emb fan)
  have nc : PEqualNP.NotBracket.notCount (relabel 6 8 emb C) = PEqualNP.NotBracket.notCount C := by
    exact nots_emb C.gates _ C.output
  have drop : ∀ x y : Fin 6 → Bool, x ≤ y → C.eval (List.ofFn x) = true →
      C.eval (List.ofFn y) = false → h x < h y := by
    intro x y hxy ex ey
    refine lt_of_le_of_ne (hm hxy) fun heq => ?_
    have k := hs x y hxy heq (wmap 6 8 emb C.output)
    rw [eval_emb, eval_emb] at k
    rw [k ex] at ey
    exact absurd ey (by decide)
  have h1 := drop a b hab ea eb
  have h2 := hm hbc
  have h3 := drop c d hcd ec ed
  have h4 := hb d
  rw [nc] at h4
  by_contra hn
  have h5 : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

def pt (m : Nat) : Fin 6 → Bool := fun i => m.testBit i

theorem main (C : Circuit) (fan : FanInTwo C)
    (hC : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (13852860522128419370 : Nat).testBit (tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C :=
  two_drops C fan (pt 16) (pt 24) (pt 28) (pt 29)
    (fun i => by revert i; decide) (fun i => by revert i; decide) (fun i => by revert i; decide)
    (by rw [hC]; decide) (by rw [hC]; decide) (by rw [hC]; decide) (by rw [hC]; decide)

end PEqualNP.Outside.L_meta_136011_aux

theorem PEqualNP.Outside.L_meta_136011 :
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (13852860522128419370 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C :=
  fun C fan hC => PEqualNP.Outside.L_meta_136011_aux.main C fan hC
