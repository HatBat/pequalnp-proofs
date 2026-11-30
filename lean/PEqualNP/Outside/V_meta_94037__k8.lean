import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94037__k8
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN


def stepW (w : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : PEqualNP.CircuitLowerBounds.Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepW x := rfl

theorem gd_left {w u : List Bool} {j : ℕ} (h : j < w.length) :
    (w ++ u).getD j false = w.getD j false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem gd_right {w u : List Bool} {j : ℕ} (h : w.length ≤ j) :
    (w ++ u).getD j false = u.getD (j - w.length) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem gd_out {w : List Bool} {j : ℕ} (h : w.length ≤ j) : w.getD j false = false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem foldl_len : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (w : List Bool),
    (gs.foldl stepW w).length = w.length + gs.length
  | [], w => by simp
  | g :: gs, w => by
    rw [List.foldl_cons, foldl_len gs]
    simp only [stepW, List.length_append, List.length_cons, List.length_nil]
    omega

theorem foldl_pre : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (w : List Bool) (j : ℕ),
    j < w.length → (gs.foldl stepW w).getD j false = w.getD j false
  | [], _, _, _ => rfl
  | g :: gs, w, j, h => by
    rw [List.foldl_cons, foldl_pre gs _ j (by simp only [stepW, List.length_append]; omega)]
    exact gd_left h

theorem xr_len (n r : ℕ) : (xr n r).length = n := by simp [xr]

theorem xr_getD {n r j : ℕ} (h : j < n) : (xr n r).getD j false = r.testBit j := by
  simp [xr, List.getD_eq_getElem?_getD, h]

def rm (q t j : ℕ) : ℕ := if j < q then j else if j = q then t else j - 1

def rmG (q t : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate) : PEqualNP.CircuitLowerBounds.Gate :=
  ⟨g.op, g.inputs.map (rm q t)⟩

theorem gd_rm {w u : List Bool} {v : Bool} {q t : ℕ} (j : ℕ) (hq : w.length = q)
    (ht : (t < q ∧ w.getD t false = v) ∨ (q + u.length ≤ t ∧ v = false)) :
    (w ++ v :: u).getD j false = (w ++ u).getD (rm q t j) false := by
  unfold rm
  by_cases h1 : j < q
  · rw [ite_eq_left h1, gd_left (by omega), gd_left (by omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : j = q
    · rw [ite_eq_left h2, gd_right (show w.length ≤ j by omega), show j - w.length = 0 by omega,
        List.getD_cons_zero]
      rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
      · rw [gd_left (by omega), ht2]
      · rw [gd_out (by simp only [List.length_append]; omega), ht2]
    · rw [ite_eq_right h2, gd_right (show w.length ≤ j by omega), gd_right (show w.length ≤ j - 1 by omega),
        show j - w.length = (j - 1 - w.length) + 1 by omega, List.getD_cons_succ]

theorem foldl_rm (q t : ℕ) (w : List Bool) (v : Bool) (hq : w.length = q) :
    ∀ (post : List PEqualNP.CircuitLowerBounds.Gate) (u : List Bool),
      ((t < q ∧ w.getD t false = v) ∨ (q + u.length + post.length ≤ t ∧ v = false)) →
      ∃ u' : List Bool, post.foldl stepW (w ++ v :: u) = w ++ v :: u' ∧
        (post.map (rmG q t)).foldl stepW (w ++ u) = w ++ u' ∧ u'.length = u.length + post.length
  | [], u, _ => ⟨u, rfl, rfl, by simp⟩
  | g :: post, u, ht => by
    obtain ⟨a, ha⟩ : ∃ a, a = g.op.eval (g.inputs.map fun i => (w ++ v :: u).getD i false) :=
      ⟨_, rfl⟩
    have hval : (rmG q t g).op.eval ((rmG q t g).inputs.map fun i => (w ++ u).getD i false) = a := by
      rw [ha]
      simp only [rmG, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]
      refine (gd_rm j hq ?_).symm
      rcases ht with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega, h2⟩
    have e1 : stepW (w ++ v :: u) g = w ++ v :: (u ++ [a]) := by
      rw [stepW, ← ha]; simp
    have e2 : stepW (w ++ u) (rmG q t g) = w ++ (u ++ [a]) := by
      rw [stepW, hval, List.append_assoc]
    obtain ⟨u', h1, h2, h3⟩ := foldl_rm q t w v hq post (u ++ [a]) (by
      rcases ht with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨?_, h2⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
        omega)
    refine ⟨u', ?_, ?_, ?_⟩
    · rw [List.foldl_cons, e1, h1]
    · rw [List.map_cons, List.foldl_cons, e2, h2]
    · rw [h3]; simp only [List.length_append, List.length_cons, List.length_nil]; omega

def Reads (i : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate) : Prop :=
  (g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ g.inputs.head? = some i) ∨
  ((g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
    i ∈ g.inputs)

def tgt (q i B : ℕ) : PEqualNP.CircuitLowerBounds.GateOp → List ℕ → ℕ
  | PEqualNP.CircuitLowerBounds.GateOp.not, _ => B
  | PEqualNP.CircuitLowerBounds.GateOp.and, [a, b] =>
    if a = i then (if b < q then b else B) else (if a < q then a else B)
  | _, _ => i

theorem tgt_ok (w : List Bool) (i B : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate)
    (hB : w.length ≤ B) (hi : i < w.length) (hwi : w.getD i false = true)
    (hop : g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.not)
    (hlen : g.inputs.length ≤ 2) (hr : Reads i g) :
    (tgt w.length i B g.op g.inputs < w.length ∧
      w.getD (tgt w.length i B g.op g.inputs) false = g.op.eval (g.inputs.map fun j => w.getD j false)) ∨
    (tgt w.length i B g.op g.inputs = B ∧ g.op.eval (g.inputs.map fun j => w.getD j false) = false) := by
  rcases g with ⟨op, ins⟩
  simp only at hop hlen hr ⊢
  rcases hop with rfl | rfl | rfl
  · have hm : i ∈ ins := by
      rcases hr with ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · exact h
    match ins, hlen, hm with
    | [a], _, hm =>
      have : a = i := by simp only [List.mem_singleton] at hm; exact hm.symm
      subst this
      left
      simp [tgt, PEqualNP.CircuitLowerBounds.GateOp.eval, hwi, hi]
    | [a, b], _, hm =>
      simp only [tgt, PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.map_nil,
        List.all_cons, List.all_nil, id, Bool.and_true]
      by_cases hai : a = i
      · subst hai
        rw [ite_eq_left rfl, hwi, Bool.true_and]
        by_cases hb : b < w.length
        · exact Or.inl ⟨by rw [ite_eq_left hb]; exact hb, by rw [ite_eq_left hb]⟩
        · right; rw [ite_eq_right hb]; exact ⟨rfl, gd_out (by omega)⟩
      · have hbi : b = i := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
          rcases hm with h | h
          · exact absurd h.symm hai
          · exact h.symm
        subst hbi
        rw [ite_eq_right hai, hwi, Bool.and_true]
        by_cases ha : a < w.length
        · exact Or.inl ⟨by rw [ite_eq_left ha]; exact ha, by rw [ite_eq_left ha]⟩
        · right; rw [ite_eq_right ha]; exact ⟨rfl, gd_out (by omega)⟩
    | [], _, hm => simp at hm
    | _ :: _ :: _ :: _, hlen, _ => exact absurd hlen (by simp)
  · have hm : i ∈ ins := by
      rcases hr with ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · exact h
    left
    refine ⟨by simp only [tgt]; exact hi, ?_⟩
    simp only [tgt, PEqualNP.CircuitLowerBounds.GateOp.eval, hwi]
    symm
    rw [List.any_eq_true]
    exact ⟨true, List.mem_map.2 ⟨i, hm, hwi⟩, rfl⟩
  · have hh : ins.head? = some i := by
      rcases hr with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · rcases h with h | h <;> cases h
    right
    refine ⟨rfl, ?_⟩
    cases ins with
    | nil => simp at hh
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      simp only [PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.headD_cons, hwi,
        Bool.not_true]

theorem indep (i : ℕ) : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (w w' : List Bool),
    w.length = w'.length → (∀ j, j ≠ i → w.getD j false = w'.getD j false) →
    (∀ g ∈ gs, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ ¬ Reads i g) →
    ∀ j, j ≠ i → (gs.foldl stepW w).getD j false = (gs.foldl stepW w').getD j false
  | [], _, _, _, h, _ => h
  | g :: gs, w, w', hl, h, hg => by
    rw [List.foldl_cons, List.foldl_cons]
    have hv : g.op.eval (g.inputs.map fun k => w.getD k false) =
        g.op.eval (g.inputs.map fun k => w'.getD k false) := by
      obtain ⟨hop, hnr⟩ := hg g List.mem_cons_self
      rcases g with ⟨op, ins⟩
      simp only at hop hnr ⊢
      rcases hop with rfl | rfl | rfl
      · have hn : i ∉ ins := fun hm => hnr (Or.inr ⟨Or.inl rfl, hm⟩)
        congr 1
        apply List.map_congr_left
        intro k hk
        exact h k (fun e => hn (e ▸ hk))
      · have hn : i ∉ ins := fun hm => hnr (Or.inr ⟨Or.inr rfl, hm⟩)
        congr 1
        apply List.map_congr_left
        intro k hk
        exact h k (fun e => hn (e ▸ hk))
      · cases ins with
        | nil => rfl
        | cons a rest =>
          have ha : a ≠ i := fun e => hnr (Or.inl ⟨rfl, by simp [e]⟩)
          simp only [PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.headD_cons]
          rw [h a ha]
    apply indep i gs
    · simp only [stepW, List.length_append, List.length_cons, List.length_nil, hl]
    · intro j hj
      by_cases hjl : j < w.length
      · simp only [stepW]
        rw [gd_left hjl, gd_left (by omega)]
        exact h j hj
      · simp only [stepW]
        rw [gd_right (by omega), gd_right (by omega), hl, hv]
    · intro g' hg'
      exact hg g' (List.mem_cons_of_mem _ hg')

theorem elim_step (n i : ℕ) (hi : i < n) (g : ℕ → Bool) (R : ℕ → Bool) (r0 r1 r2 : ℕ)
    (h0 : R r0 = true) (h1 : R r1 = true) (h2 : R r2 = true)
    (hflip : ∀ j < n, j ≠ i → r0.testBit j = r1.testBit j) (hg : g r0 ≠ g r1)
    (hg2 : g r2 ≠ r2.testBit i)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (hC : PEqualNP.MetaComplexity.FanInTwo C)
    (hev : ∀ r, R r = true → C.eval (xr n r) = g r) :
    ∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C' ∧
      C'.gates.length + 1 ≤ C.gates.length ∧
      ∀ r, (R r && r.testBit i) = true → C'.eval (xr n r) = g r := by
  classical
  have hop : ∀ g' ∈ C.gates, (g'.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g'.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g'.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧
      g'.inputs.length ≤ 2 := by
    intro g' hg'
    obtain ⟨ha, hb⟩ := hC g' hg'
    refine ⟨?_, hb⟩
    simpa using ha
  by_cases hr : ∃ g' ∈ C.gates, Reads i g'
  · obtain ⟨gg, hmem, hrd⟩ := hr
    obtain ⟨pre, post, hgs⟩ := List.append_of_mem hmem
    obtain ⟨q, hq⟩ : ∃ q, q = n + pre.length := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = n + pre.length + post.length := ⟨_, rfl⟩
    obtain ⟨t, htd⟩ : ∃ t, t = tgt q i B gg.op gg.inputs := ⟨_, rfl⟩
    refine ⟨⟨pre ++ post.map (rmG q t), rm q t C.output⟩, ?_, ?_, ?_⟩
    · intro g' hg'
      rcases List.mem_append.1 hg' with h | h
      · exact hC g' (by rw [hgs]; exact List.mem_append_left _ h)
      · obtain ⟨g'', hg'', rfl⟩ := List.mem_map.1 h
        have := hC g'' (by rw [hgs]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hg''))
        simpa [rmG] using this
    · rw [hgs]
      simp only [List.length_append, List.length_map, List.length_cons]
      omega
    · intro r hr
      simp only [Bool.and_eq_true] at hr
      obtain ⟨hR, hbit⟩ := hr
      rw [← hev r hR]
      obtain ⟨w, hw⟩ : ∃ w, w = pre.foldl stepW (xr n r) := ⟨_, rfl⟩
      have hwl : w.length = q := by rw [hw, foldl_len, xr_len, hq]
      have hwi : w.getD i false = true := by
        rw [hw, foldl_pre _ _ _ (by rw [xr_len]; exact hi), xr_getD hi, hbit]
      have ht := tgt_ok w i B gg (by omega) (by omega) hwi (hop gg hmem).1 (hop gg hmem).2 hrd
      rw [hwl, ← htd] at ht
      obtain ⟨v, hv⟩ : ∃ v, v = gg.op.eval (gg.inputs.map fun j => w.getD j false) := ⟨_, rfl⟩
      rw [← hv] at ht
      obtain ⟨u', e1, e2, e3⟩ := foldl_rm q t w v hwl post [] (by
        rcases ht with h | ⟨h1, h2⟩
        · exact Or.inl h
        · refine Or.inr ⟨?_, h2⟩
          simp only [List.length_nil]
          omega)
      have hs : stepW w gg = w ++ v :: [] := by rw [stepW, hv]
      rw [List.append_nil] at e2
      simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq]
      rw [hgs, List.foldl_append, List.foldl_append, List.foldl_cons, ← hw, hs, e1, e2]
      symm
      apply gd_rm _ hwl
      rcases ht with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨?_, h2⟩
        rw [e3]
        simp only [List.length_nil]
        omega
  · exfalso
    simp only [not_exists, not_and] at hr
    have hout : C.output ≠ i := by
      intro ho
      apply hg2
      rw [← hev r2 h2]
      simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq, ho]
      rw [foldl_pre _ _ _ (by rw [xr_len]; exact hi), xr_getD hi]
    apply hg
    rw [← hev r0 h0, ← hev r1 h1]
    simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq]
    refine indep i C.gates (xr n r0) (xr n r1) (by rw [xr_len, xr_len]) ?_
      (fun g' hg' => ⟨(hop g' hg').1, hr g' hg'⟩) C.output hout
    intro j hj
    by_cases hjn : j < n
    · rw [xr_getD hjn, xr_getD hjn]
      exact hflip j hjn hj
    · rw [gd_out (by rw [xr_len]; omega), gd_out (by rw [xr_len]; omega)]

theorem sat_of_rows (n s : ℕ) (g : ℕ → Bool) (rows : List ℕ) (hrows : ∀ r ∈ rows, r < 2 ^ n)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (hC : PEqualNP.MetaComplexity.FanInTwo C)
    (hsz : C.gates.length ≤ s) (hev : ∀ r ∈ rows, C.eval (xr n r) = g r) :
    FormulaSat (enc2 n s g rows) := by
  have hv := valid_ofCirc n s g (· ∈ rows) C hC hsz hev
  obtain ⟨M, hM, hnf, hlx⟩ := exists_nf2 ⟨_, hv⟩
  exact ⟨val n s M, enc2_sat hrows hM hnf hlx⟩

theorem elim_at (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (hC : PEqualNP.MetaComplexity.FanInTwo C)
    (pre post : List PEqualNP.CircuitLowerBounds.Gate) (gg : PEqualNP.CircuitLowerBounds.Gate)
    (hgs : C.gates = pre ++ gg :: post) (t : ℕ) (X : List Bool → Prop)
    (hX : ∀ x, X x → x.length = n ∧
      ((t < n + pre.length ∧ (pre.foldl stepW x).getD t false =
          gg.op.eval (gg.inputs.map fun j => (pre.foldl stepW x).getD j false)) ∨
       (t = n + pre.length + post.length ∧
          gg.op.eval (gg.inputs.map fun j => (pre.foldl stepW x).getD j false) = false))) :
    ∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C' ∧
      C'.gates.length + 1 ≤ C.gates.length ∧ ∀ x, X x → C'.eval x = C.eval x := by
  refine ⟨⟨pre ++ post.map (rmG (n + pre.length) t), rm (n + pre.length) t C.output⟩, ?_, ?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.1 hg' with h | h
    · exact hC g' (by rw [hgs]; exact List.mem_append_left _ h)
    · obtain ⟨g'', hg'', rfl⟩ := List.mem_map.1 h
      have := hC g'' (by rw [hgs]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hg''))
      simpa [rmG] using this
  · rw [hgs]
    simp only [List.length_append, List.length_map, List.length_cons]
    omega
  · intro x hx
    obtain ⟨hxl, ht⟩ := hX x hx
    obtain ⟨w, hw⟩ : ∃ w, w = pre.foldl stepW x := ⟨_, rfl⟩
    rw [← hw] at ht
    have hwl : w.length = n + pre.length := by rw [hw, foldl_len, hxl]
    obtain ⟨v, hv⟩ : ∃ v, v = gg.op.eval (gg.inputs.map fun j => w.getD j false) := ⟨_, rfl⟩
    rw [← hv] at ht
    obtain ⟨u', e1, e2, e3⟩ := foldl_rm (n + pre.length) t w v hwl post [] (by
      rcases ht with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨?_, h2⟩
        simp only [List.length_nil]
        omega)
    have hs : stepW w gg = w ++ v :: [] := by rw [stepW, hv]
    rw [List.append_nil] at e2
    simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq]
    rw [hgs, List.foldl_append, List.foldl_append, List.foldl_cons, ← hw, hs, e1, e2]
    symm
    apply gd_rm _ hwl
    rcases ht with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, h2⟩
      rw [e3]
      simp only [List.length_nil]
      omega

theorem indepD (D : ℕ → Prop) : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (w w' : List Bool),
    w.length = w'.length → (∀ j, ¬ D j → w.getD j false = w'.getD j false) →
    (∀ g ∈ gs, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ ∀ d, D d → ¬ Reads d g) →
    ∀ j, ¬ D j → (gs.foldl stepW w).getD j false = (gs.foldl stepW w').getD j false
  | [], _, _, _, h, _ => h
  | g :: gs, w, w', hl, h, hg => by
    rw [List.foldl_cons, List.foldl_cons]
    have hv : g.op.eval (g.inputs.map fun k => w.getD k false) =
        g.op.eval (g.inputs.map fun k => w'.getD k false) := by
      obtain ⟨hop, hnr⟩ := hg g List.mem_cons_self
      rcases g with ⟨op, ins⟩
      simp only at hop hnr ⊢
      rcases hop with rfl | rfl | rfl
      · congr 1
        apply List.map_congr_left
        intro k hk
        exact h k (fun hd => hnr k hd (Or.inr ⟨Or.inl rfl, hk⟩))
      · congr 1
        apply List.map_congr_left
        intro k hk
        exact h k (fun hd => hnr k hd (Or.inr ⟨Or.inr rfl, hk⟩))
      · cases ins with
        | nil => rfl
        | cons a rest =>
          have ha : ¬ D a := fun hd => hnr a hd (Or.inl ⟨rfl, rfl⟩)
          simp only [PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.headD_cons]
          rw [h a ha]
    apply indepD D gs
    · simp only [stepW, List.length_append, List.length_cons, List.length_nil, hl]
    · intro j hj
      by_cases hjl : j < w.length
      · simp only [stepW]
        rw [gd_left hjl, gd_left (by omega)]
        exact h j hj
      · simp only [stepW]
        rw [gd_right (by omega), gd_right (by omega), hl, hv]
    · intro g' hg'
      exact hg g' (List.mem_cons_of_mem _ hg')

theorem first_dec {α : Type} (P : α → Prop) : ∀ (l : List α), (∃ g ∈ l, P g) →
    ∃ pre g post, l = pre ++ g :: post ∧ P g ∧ ∀ g' ∈ pre, ¬ P g'
  | [], h => by simp at h
  | a :: l, h => by
    classical
    by_cases ha : P a
    · exact ⟨[], a, l, rfl, ha, by simp⟩
    · obtain ⟨g, hg, hp⟩ := h
      have hl : ∃ g ∈ l, P g :=
        ⟨g, (List.mem_cons.1 hg).resolve_left (fun e => ha (e ▸ hp)), hp⟩
      obtain ⟨pre, g', post, h1, h2, h3⟩ := first_dec P l hl
      refine ⟨a :: pre, g', post, by rw [h1]; rfl, h2, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact h3 x hx

def tgt0 (q i B : ℕ) : PEqualNP.CircuitLowerBounds.GateOp → List ℕ → ℕ
  | PEqualNP.CircuitLowerBounds.GateOp.or, [a, b] =>
    if a = i then (if b < q then b else B) else (if a < q then a else B)
  | _, _ => B

theorem tgt0_ok (w : List Bool) (i B : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate)
    (hwi : w.getD i false = false)
    (hop : g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or)
    (hlen : g.inputs.length ≤ 2) (hm : i ∈ g.inputs) :
    (tgt0 w.length i B g.op g.inputs < w.length ∧
      w.getD (tgt0 w.length i B g.op g.inputs) false = g.op.eval (g.inputs.map fun j => w.getD j false)) ∨
    (tgt0 w.length i B g.op g.inputs = B ∧ g.op.eval (g.inputs.map fun j => w.getD j false) = false) := by
  rcases g with ⟨op, ins⟩
  simp only at hop hlen hm ⊢
  rcases hop with rfl | rfl
  · right
    refine ⟨by cases ins <;> rfl, ?_⟩
    simp only [PEqualNP.CircuitLowerBounds.GateOp.eval]
    rw [List.all_eq_false]
    exact ⟨false, List.mem_map.2 ⟨i, hm, hwi⟩, by simp⟩
  · match ins, hlen, hm with
    | [a], _, hm =>
      have : a = i := by simp only [List.mem_singleton] at hm; exact hm.symm
      subst this
      right
      refine ⟨rfl, ?_⟩
      simp only [PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, Bool.or_false, hwi]
    | [a, b], _, hm =>
      simp only [tgt0, PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.map_nil,
        List.any_cons, List.any_nil, id, Bool.or_false]
      by_cases hai : a = i
      · subst hai
        rw [ite_eq_left rfl, hwi, Bool.false_or]
        by_cases hb : b < w.length
        · exact Or.inl ⟨by rw [ite_eq_left hb]; exact hb, by rw [ite_eq_left hb]⟩
        · right; rw [ite_eq_right hb]; exact ⟨rfl, gd_out (by omega)⟩
      · have hbi : b = i := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
          rcases hm with h | h
          · exact absurd h.symm hai
          · exact h.symm
        subst hbi
        rw [ite_eq_right hai, hwi, Bool.or_false]
        by_cases ha : a < w.length
        · exact Or.inl ⟨by rw [ite_eq_left ha]; exact ha, by rw [ite_eq_left ha]⟩
        · right; rw [ite_eq_right ha]; exact ⟨rfl, gd_out (by omega)⟩
    | [], _, hm => simp at hm
    | _ :: _ :: _ :: _, hlen, _ => exact absurd hlen (by simp)

def NotI (i : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate) : Prop :=
  g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ g.inputs.head? = some i

theorem notI_val {i : ℕ} {g : PEqualNP.CircuitLowerBounds.Gate} (h : NotI i g) (w : List Bool) :
    g.op.eval (g.inputs.map fun j => w.getD j false) = !w.getD i false := by
  rcases g with ⟨op, ins⟩
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  subst h1
  cases ins with
  | nil => simp at h2
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at h2
    subst h2
    simp only [PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.headD_cons]

theorem elim_step0 (n i : ℕ) (hi : i < n) (g : ℕ → Bool) (R : ℕ → Bool) (r0 r1 r2 r3 : ℕ)
    (h0 : R r0 = true) (h1 : R r1 = true) (h2 : R r2 = true) (h3 : R r3 = true)
    (hflip : ∀ j < n, j ≠ i → r0.testBit j = r1.testBit j) (hg : g r0 ≠ g r1)
    (hg2 : g r2 ≠ r2.testBit i) (hg3 : g r3 ≠ !r3.testBit i)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (hC : PEqualNP.MetaComplexity.FanInTwo C)
    (hev : ∀ r, R r = true → C.eval (xr n r) = g r) :
    ∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C' ∧
      C'.gates.length + 1 ≤ C.gates.length ∧
      ∀ r, (R r && !r.testBit i) = true → C'.eval (xr n r) = g r := by
  classical
  have hop : ∀ g' ∈ C.gates, (g'.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g'.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g'.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧
      g'.inputs.length ≤ 2 := by
    intro g' hg'
    obtain ⟨ha, hb⟩ := hC g' hg'
    refine ⟨?_, hb⟩
    simpa using ha
  let X : List Bool → Prop := fun x => ∃ r, x = xr n r ∧ (R r && !r.testBit i) = true
  have fin : (∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C' ∧
      C'.gates.length + 1 ≤ C.gates.length ∧ ∀ x, X x → C'.eval x = C.eval x) →
      ∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C' ∧
      C'.gates.length + 1 ≤ C.gates.length ∧
      ∀ r, (R r && !r.testBit i) = true → C'.eval (xr n r) = g r := by
    rintro ⟨C', h1, h2, h3⟩
    refine ⟨C', h1, h2, fun r hr => ?_⟩
    rw [h3 _ ⟨r, rfl, hr⟩]
    simp only [Bool.and_eq_true] at hr
    exact hev r hr.1
  have hXi : ∀ x, X x → x.length = n ∧ x.getD i false = false := by
    rintro x ⟨r, rfl, hr⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
    exact ⟨xr_len n r, by rw [xr_getD hi, hr.2]⟩
  by_cases hA : ∃ gg ∈ C.gates, (gg.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      gg.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ i ∈ gg.inputs
  · obtain ⟨gg, hmem, hab, hm⟩ := hA
    obtain ⟨pre, post, hgs⟩ := List.append_of_mem hmem
    apply fin
    refine elim_at n C hC pre post gg hgs (tgt0 (n + pre.length) i (n + pre.length + post.length) gg.op gg.inputs)
      X fun x hx => ⟨(hXi x hx).1, ?_⟩
    have hwl : (pre.foldl stepW x).length = n + pre.length := by rw [foldl_len, (hXi x hx).1]
    have hwi : (pre.foldl stepW x).getD i false = false := by
      rw [foldl_pre _ _ _ (by rw [(hXi x hx).1]; exact hi), (hXi x hx).2]
    have := tgt0_ok (pre.foldl stepW x) i (n + pre.length + post.length) gg hwi hab (hop gg hmem).2 hm
    rw [hwl] at this
    exact this
  by_cases hB : ∃ gg ∈ C.gates, NotI i gg
  · obtain ⟨pre, g1, rest, hgs, hn1, hpre⟩ := first_dec (NotI i) C.gates hB
    by_cases hB1 : ∃ g2 ∈ rest, NotI i g2
    · obtain ⟨g2, hm2, hn2⟩ := hB1
      obtain ⟨mid, post, hrest⟩ := List.append_of_mem hm2
      apply fin
      refine elim_at n C hC (pre ++ g1 :: mid) post g2 (by rw [hgs, hrest]; simp) (n + pre.length)
        X fun x hx => ⟨(hXi x hx).1, Or.inl ⟨by simp only [List.length_append, List.length_cons]; omega, ?_⟩⟩
      have hl : (pre.foldl stepW x).length = n + pre.length := by rw [foldl_len, (hXi x hx).1]
      have hl1 : (stepW (pre.foldl stepW x) g1).length = n + pre.length + 1 := by
        simp only [stepW, List.length_append, List.length_cons, List.length_nil, hl]
      rw [notI_val hn2, List.foldl_append, List.foldl_cons,
        foldl_pre mid _ (n + pre.length) (by omega), foldl_pre mid _ i (by omega)]
      simp only [stepW]
      rw [gd_right (show (pre.foldl stepW x).length ≤ n + pre.length by omega),
        gd_left (show i < (pre.foldl stepW x).length by omega), hl, Nat.sub_self, List.getD_cons_zero,
        notI_val hn1]
    by_cases hB2 : ∃ h ∈ rest, Reads (n + pre.length) h
    · obtain ⟨hh, hmh, hrh⟩ := hB2
      obtain ⟨mid, post, hrest⟩ := List.append_of_mem hmh
      have hmem : hh ∈ C.gates := by rw [hgs]; simp [hmh]
      apply fin
      refine elim_at n C hC (pre ++ g1 :: mid) post hh (by rw [hgs, hrest]; simp)
        (tgt (n + (pre ++ g1 :: mid).length) (n + pre.length)
          (n + (pre ++ g1 :: mid).length + post.length) hh.op hh.inputs)
        X fun x hx => ⟨(hXi x hx).1, ?_⟩
      have hwl : ((pre ++ g1 :: mid).foldl stepW x).length = n + (pre ++ g1 :: mid).length := by
        rw [foldl_len, (hXi x hx).1]
      have hwt : ((pre ++ g1 :: mid).foldl stepW x).getD (n + pre.length) false = true := by
        have hl : (pre.foldl stepW x).length = n + pre.length := by rw [foldl_len, (hXi x hx).1]
        have hl1 : (stepW (pre.foldl stepW x) g1).length = n + pre.length + 1 := by
          simp only [stepW, List.length_append, List.length_cons, List.length_nil, hl]
        rw [List.foldl_append, List.foldl_cons, foldl_pre mid _ (n + pre.length) (by omega)]
        simp only [stepW]
        rw [gd_right (show (pre.foldl stepW x).length ≤ n + pre.length by omega), hl, Nat.sub_self,
          List.getD_cons_zero, notI_val hn1,
          foldl_pre pre x i (by rw [(hXi x hx).1]; exact hi), (hXi x hx).2]
        rfl
      have := tgt_ok ((pre ++ g1 :: mid).foldl stepW x) (n + pre.length)
        (n + (pre ++ g1 :: mid).length + post.length) hh (by omega)
        (by rw [hwl]; simp only [List.length_append, List.length_cons]; omega) hwt
        (hop hh hmem).1 (hop hh hmem).2 hrh
      rw [hwl] at this
      exact this
    exfalso
    simp only [not_exists, not_and] at hA hB1 hB2
    have hm1 : g1 ∈ C.gates := by rw [hgs]; simp
    have hnr : ∀ g' ∈ C.gates, ¬ NotI i g' → ¬ Reads i g' := by
      intro g' hg' hn hr
      rcases hr with h | ⟨h, hm⟩
      · exact hn h
      · exact hA g' hg' h hm
    have runs : ∀ r r' : ℕ, (∀ j < n, j ≠ i → r.testBit j = r'.testBit j) →
        ∀ j, j ≠ i → j ≠ n + pre.length →
        (C.gates.foldl stepW (xr n r)).getD j false = (C.gates.foldl stepW (xr n r')).getD j false := by
      intro r r' hrr j hj1 hj2
      have hl : ∀ r, (pre.foldl stepW (xr n r)).length = n + pre.length := fun r => by
        rw [foldl_len, xr_len]
      have hpre' : ∀ j, j ≠ i → (pre.foldl stepW (xr n r)).getD j false =
          (pre.foldl stepW (xr n r')).getD j false := by
        refine indepD (· = i) pre (xr n r) (xr n r') (by rw [xr_len, xr_len]) ?_ ?_
        · intro j hj
          by_cases hjn : j < n
          · rw [xr_getD hjn, xr_getD hjn]; exact hrr j hjn hj
          · rw [gd_out (by rw [xr_len]; omega), gd_out (by rw [xr_len]; omega)]
        · intro g' hg'
          have hg'C : g' ∈ C.gates := by rw [hgs]; simp [hg']
          refine ⟨(hop g' hg'C).1, fun d hd => ?_⟩
          rw [hd]
          exact hnr g' hg'C (hpre g' hg')
      rw [hgs, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons]
      refine indepD (fun d => d = i ∨ d = n + pre.length) rest _ _ (by simp [stepW, hl]) ?_ ?_ j
        (by rintro (h | h) <;> contradiction)
      · intro j' hj'
        simp only [not_or] at hj'
        simp only [stepW]
        by_cases hjl : j' < n + pre.length
        · rw [gd_left (by rw [hl]; exact hjl), gd_left (by rw [hl]; exact hjl)]
          exact hpre' j' hj'.1
        · rw [gd_right (by rw [hl]; omega), gd_right (by rw [hl]; omega), hl, hl]
          have : j' - (n + pre.length) ≠ 0 := by omega
          obtain ⟨m, hm⟩ : ∃ m, j' - (n + pre.length) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero this).symm⟩
          rw [hm, List.getD_cons_succ, List.getD_cons_succ]
      · intro g' hg'
        have hg'C : g' ∈ C.gates := by rw [hgs]; simp [hg']
        refine ⟨(hop g' hg'C).1, fun d hd => ?_⟩
        rcases hd with rfl | rfl
        · exact hnr g' hg'C (hB1 g' hg')
        · exact hB2 g' hg'
    by_cases ho1 : C.output = i
    · apply hg2
      rw [← hev r2 h2]
      simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq, ho1]
      rw [foldl_pre _ _ _ (by rw [xr_len]; exact hi), xr_getD hi]
    by_cases ho2 : C.output = n + pre.length
    · apply hg3
      rw [← hev r3 h3]
      simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq, ho2]
      have hl : (pre.foldl stepW (xr n r3)).length = n + pre.length := by rw [foldl_len, xr_len]
      have hl1 : (stepW (pre.foldl stepW (xr n r3)) g1).length = n + pre.length + 1 := by
        simp only [stepW, List.length_append, List.length_cons, List.length_nil, hl]
      rw [hgs, List.foldl_append, List.foldl_cons, foldl_pre rest _ (n + pre.length) (by omega)]
      simp only [stepW]
      rw [gd_right (show (pre.foldl stepW (xr n r3)).length ≤ n + pre.length by omega), hl,
        Nat.sub_self, List.getD_cons_zero, notI_val hn1,
        foldl_pre pre (xr n r3) i (by rw [xr_len]; exact hi), xr_getD hi]
    apply hg
    rw [← hev r0 h0, ← hev r1 h1]
    simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq]
    exact runs r0 r1 hflip C.output ho1 ho2
  · exfalso
    simp only [not_exists, not_and] at hA hB
    have hout : C.output ≠ i := by
      intro ho
      apply hg2
      rw [← hev r2 h2]
      simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq, ho]
      rw [foldl_pre _ _ _ (by rw [xr_len]; exact hi), xr_getD hi]
    apply hg
    rw [← hev r0 h0, ← hev r1 h1]
    simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, wires_eq]
    refine indepD (· = i) C.gates (xr n r0) (xr n r1) (by rw [xr_len, xr_len]) ?_ ?_ C.output hout
    · intro j hj
      by_cases hjn : j < n
      · rw [xr_getD hjn, xr_getD hjn]
        exact hflip j hjn hj
      · rw [gd_out (by rw [xr_len]; omega), gd_out (by rw [xr_len]; omega)]
    · intro g' hg'
      refine ⟨(hop g' hg').1, fun d hd => ?_⟩
      rw [hd]
      rintro (h | ⟨h, hm⟩)
      · exact hB g' hg' h
      · exact hA g' hg' h hm

def fn (x : Fin 7 → Bool) : Bool := (22706260632414199004730082301926773535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]

def F : List (List ℕ) := enc2 7 4 (rowFun 7 fn) rows

def c_Kw_0 : List Nat := [
0x10b6299430931067f8411670006c09c36522233cfe9101d86bc759ae000a1400000000000000000000000000000000000000000000000000000000000000000000000000000003646c600000000000d8800000000a100000000000000000000d840013726c7f1b01fb3f47e4fc1f700000000000000001af800000000000006bc000000006ba000000000000000000000000000000000000000006b8001418006b6d69ac8000000e4528ea19c4d49a1ad2664c80010f21c598d61ab3ec594fab58000000000000000000000000000000000000001ab800000001ab000000114268810c62484889011e238003556a86a8001f43e6a0940a800002913f8a34fc9f53e27b00000000000000000000000000000000000000000000000d4c74b521683a0f927a000d44003500009e400000000000000004f0001a7800000000000000000000034e00000000000000000000000000000000000000000000000000000000000000034d0003353b8e73e2d30f834b0000013b0000009d400000000000000000000000000000000000000000001a50000007bc98a744e6d2539271000d200000068ed1800000000001a290d0006a4002703507b937a6e4da9b000000000d10000000000000000000000000000000000000000000000000068600000000000000001a7000d08d300034ad040034000000000000000001359a4000cfd9f0004d40000000000000000000346234f6a692600006600025e00000000000cf4000000000000000000000000000000000000e6000cf0f60004d0cec0033a00000000000000000003390000000000000000000000000000000002182ccd1338000000d080000000097000000cdc658200521103101f0980780e0ca340230000b200042c5119f2c8394000c900005c000000006780000066c0019a80000000000000000000000b1000cd1338004ccccc00332000000130000001680006102c3202ca654c898d98b3065e0500010a00067425a622c60f40683418e3906308b0000019732d6587acce1ea4c2cad300000000000000065400000000000000000000000000025f000000000000000000000000066c001e96529799425d000970000000000000025b64e0012d00064c7a00025900000096a580c04b0f392b2540b4f30e300000000325000000000000000000000000095c000006489580025518a00000000000000000000000000000000000191800000000cd1992c4c8800321640000f28c4000950948e214210c198250b04242b8800005858f87f2c057c8412863c2c18eb1c0000000031b00000000000000000001e400094c001e30000018d0000000005780000049c0007e24c158450380ea3843a04a00041c0015e33065c2485f3c4380f08df0000018c80063000000000000780000000000000031700000000000000000000000000000000000000000316000000000004a4944002500000012780062a000003140009380031320c77ccb1de49a1cc00195000000000000000000000000000000000000000000004980000024b00000000000624000000000000000000024ac4588000494001249240009203902c0bc0ac1b8a00641540010548e91891a45488225219dd00000000000000000000003b80000000000000000000000000aea42000c3cca1db110768c9992322174001d9482c389124047e8f91e8de00027d1e1d861a8ed8630b000000000000000000030a000000000000000011d000000c2400308000c1c00306000000000000002b8000000000000000060a21d821900000000000000000181b0200000000000472000000000000000000000000000000000c04003004700000007d5fe0c51b83005075c0e95c000bf97eafc5f61c51b2fa000000000000000000023500000000000000000eb000000be4adaf84688cd1901500000061af75ec8c57a95a2b21500984801606c0700600a02801809,
0x1000001e3800000000000000000000000078c0000000000000000000000f140000000000000000000000003c40000000000000000000000786f0800000000f05e03bf77cef5de3bb000888000001584748000000000000000000000003ba00000000000000001680007720000022100000110000000001679ca000ee000000392edcbe000000000e40000001483e0ff000001db000000000000000000000021f0000010f0000000016721d00000000000000001da800000001668000003f85f14c00000000023768000238460da0000006c0000004d8000000004d0fd43800000000000000000005981ec000007660000000059686c1b000000364000000003602086b0000005e8000000004c81900071c0000038c5ed65000764001d88000000000000000000000000000000002c90000000017a000000bcbb0590b1d63000000b140000038ab10bc000586b08288002ee35ca5ac11f82ac000000000000000075e0000021a000000bb2c01f60015f80000000000000000eb8000000000005e00075a3e8a500057c5d4a48247588642803c130710350697560004b948430470341c300000000000000af55e0000005d00000000085c7cabb000000202ba00013c550f817619c6b0852e60015c9c22e4ea8a3866000ea4000000007055c000000001d4000000000000000000000000000000000000000000003a7000001d32b742c000002b60008540000056aad1d2800000acc3d0002e246d5921428c46800000000001d200000000000000000001d1ba2562000002b000000000000000e84000000000007b800740abd0980073e514a202a0085c0a184e1742e4548652de000b70d52da5b08c9c073c00000000000ab80000000000000000000e74dfb9c000ab47b1427366f87a8b82821e47a1bd42400108b9a420e65560f300083d07000150e61cbb960000000000000000000000000e54002ab000000000000000000000000000155394000e4c538000003c800392000000002a95500006a000000a9dc88000005ac00390000001c7b8e000000002a6000000000000000000000000000000000000000000000000008c0000000000000071a500de0110f0835c620c7164fc69896714000002a5548e240038870e00000000000e1800000000a8c00000000e15c200000000011383704e050593e414a8950917412000000007000010413d0001dc00000000000002a053ea794ea9c536a680037f00000000000000000000000000000000000081c000000000000000000000000000000000000003760000000000000000000000000000000003c40000000000000000000000000000000000002f40c6e94cb7e000a60002970004580013c00000000000000000000000000000000000000000000372000000000000000000000000000000000df40000000000000000000000000000000000008400000000000000000000000000000000000006102895370a58000f052a3bc5bb7c16c810000000b80009d80000000000000000000000000000000000000000000000000000000000000000000052800000000000000000000000000000000080c321b71dc00101293000a49489b6520dec0028f0760008a800000de9bcb7851ca354628b000000001b5000001450006eedd9bab74000000000000000000000000000000000000000000000000000000000000000000000a25b980027400000000000000000000005a8001b400000000000000000000000005a45ab726e2dc00036f366db9b6800000db0000000000000000000000000000000dadb5000272000000006d200000000000000000000000000000000000000000000804b41b200000000000000001000000000841703f228348138ed1a20f86803500044c4a000224000000006d07fc00000000a200000000000000000000000000000006c4000006ce000000006cc001438000000e83b000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010800041f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083b070ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000106e0d15700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010660c156000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082f058aa80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004152a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054c000000000000000000000000000000000000005e200000000000000002f000000000000000bbc0000000000177000000bb40000000000000000000000a92ec2421c0a8c1400104c6e9d331e8c0c71202a047cc6800824410610dc13c53c6094e15a000002eb822ba974c105d040c0040f1b6b9d7322f3a4744c622e3a000000000000000000000000000000081c62d72c0d81902e0540981101c00406000000000000000000000000000000000000000000005c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc6018a39e534c498830e61971a2d4588acc2ae2308b8602c0480700800401800b80003ff000ff96fa2a5bcff56eadc000000003fc000fedfd0007f2fe00000000000000000000000000107eeb6dfb3f57e8fcdf92da7e2b65f82d87de8a44ea2844e60ce70da5aefb9f6bec7d6001f50007d2899f43e77ccf94c100000000000000000000000007c8001f1ad6000000e6a25302600e61cb000f896a800000001f0800000b5169ad27c0000bfa242fc88c4e17d084408000bf0a606880bdf23c219ef3dd7b8000003db7b4f65ec000000f5c0600701e00000002010004090000001b9eb3d500000000000000000000007a800000000000000000007a60000000000000000000000f480000000000000000000f440000000000000000000f400000000000000000000f3c0000000000000000000001e700000000000000000000003cd00000000000000000003cc0000000000000000168bcb794f25e4000,
0x185109e132f43aabccea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bca1242384508400000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
0x10fc8c210fc4c31002c0009ea8c2e1ab4279011cb0d02ccb1109d5be50e49bd50e20b0b0b4cb090b496620c1965201c0b15001c0009a410e04340b122c38b061624008000c26d011cb0d0600b0b05fcb09072cb1104c058e0015bcf082458b08cc58908c858708c45930000b15001c0009a4164d4328b122c38b06164058c161000309b0053351c22c350c22a34ec37334f437434fc375350437635142893534222a31411d0001e1e3528d481f1c20d00145870754585005058f036964f0a8964d00845910278008002058b09b858908b9668088c0030298b1103a0b0d02ccb0b039dbe5074058d09bc005029cb13028cb0f0289bea09acb15001c5930000007083669101050e706a10e006910d8099d0d0058d0cc09950ca01610c80589998006199a010199c08699a003f19a808719b0072542e0f214260f1141e0f0541a0efd4180ef94160ef400066d88e10d441d10458008073164a030858e001458b09b858908b8587074458507405910f8cb10011cb0d09b4b0b09b0b0907c4b0709e45930000b15001c58d09bc0009a41be543650d14324b122c3800600101d0002000304f00090b9964b0bd80004324b0e1634006001026f002000304f00090b9564b0bd40004324b0c162c006001026e002000304f000908b964b08c00004324b0a1624006001022e002000304f0009074564b0bd00004324b08161c00600101d1002000304f0009074164b05640004324b06161400600101d0001458b08e058908b85870744585074165b0a940080020003081c5910f8858f060058d0f85bcd0d1859300000009a410d94324b0d2c28b082c18006001026d001458901c05870744585074165302540080020003081c5910b5458f05fc58d0b5058b0f81bcd0d145930000b0709e4b0907c40009a41be543450c92c2c006001026c011cb130d48b0f0d45be409acb1109f8b0d09f4b0b09f0b0909ecb0709e80006fa90e64384b14164826b001458f036858b0b9458908b85870744585074000800200050e5c591027858d075d668088c00302980070834b0709e8b0909ecb0b09f0b0d09f4b1109f80006fa9be443990e1164826b00145910c2058d0c1d6620aa40040020009083858f08ec58b0c3058908e85870c2c5850c28007083400302980006f9166843990e116482230f668c5047400035342220f628c504740001f2c1ed0f5e8c5047400008ec17d006199900cc35000108da002835708848dd069c8d909b88d709b48d509b08d309ad9b707b48df0b8ce5e0560e5b0a34e590a30e570a2ce550a29f1a09bc35302ace610a7ce5d0a75f380a64e6305f08e10104e6508888e3026e6900214e67088c8e505f67aa04754160ef43550ee88e70eed4350ece9df0eace690ef0000a31411d00288dd00308d9047c8d7053c8d504788d3063199901a8356001035103fc8db07b48e505f48e3026c8e1010435302ac8df0b8ce5e0560e67088ce5d0a74e6305f26900214e570a2ce590a30e550a28e610a7df380a64e65088a7aa0474e5b0a35f1a09bc8e70eed4160ef43550ee94350ecce690ef29df0eac000a3159b707b400a236401b235c0162354025234c013237422f6688022668406b667407a666c035237c26f236c1ed0d5800466d83cb0d44098397c378239417d238c09b23840419a400859ea811d0d4c0ab7ce0299239c3bb50842d050783c150683bf50603be0d543ba50583bd50d43b300028c57c6826f0a64000a315f380a643cc66d83cb0d440987c6c29950583bd00028c57ce02990560e610de4e5d0ddce67088ce650888e6305f269002167aa0474e550a64e570a68e590a6ce5b0a70e5f0a78e690ef0000a315f387c6c29900288dd08bc8d9047c8d7053c8d504788d30630356001035304708df09bc8db07b48e505f48e3026c8e1010669002167aa0474e550a64e570a68e590a6ce5b0a70e5f0a788e70eec3550ee94350ecc000a315f3866dc3500f3000a237c03c236c03366600bc0d480040d5c22123741a7236426e235c26d235426c234c26b239417d238c09b23840419a400859ea811d239c3bb50583bd0d543ba50d43b300028c57c699b60d403cb0f521220ecc00050d43b30f4e1220ecc00050cc3ca0f4a1220ecc00050c43c90f461220ecc00050b83c80f421220ecc00050b43c70f3e1220ecc00050ac3c60f3a1220ecc00050a03c50f361220ecc00050983c40f321220ecc00050943c30f2e1220ecc000508c3c20b421220ecc00050842d00f1a1220ecc00050783c10f161220ecc00050703c00f121220ecc00050683bf0f0e1220ecc00050603be0f061220ecc00050583bd0f769df0eac00039a43bc0f729df0eac000239c3bb0f6e9df0eac0000d543ba0f569df0eac00084883b30f2211c0ee90d201de11f0f2400601b51ec000e1210f2a690021412000053060eae1230b427aa047423a0f594200ece8c40f783540f6a10f0eee1110ef21130ef61150efa1170efe11b0f021190f1e1250f08000a77c3ab,
0x100687bf09807bd0ca87bb097d89d0b242360024239013c7b910747c708ac7c5100c7c30b7de1e0a25e0a0098d44014cd4b04dc7c909f8d470338d43043cd4103acd3f06b8d3d03a8d3b06b47cb07b423b05f68c50474d4d08880009ea9e014c693064788d4830bc7c01a7c23c09700263510053782c04f352c137351c0ce08e0009780028d3524254350c22908dc06508f425c35042dd34fc3fc34f42dc34ec2db61fc05e0d5c035353422208ec17da31411d50603be000199b4c192fd47888e31f0469f0488254000811f013411d03c91ed007d1e201299a301b19980060350001035302adf24005df3801d9306008d31a0719889009189d07a4121003a7ab026d765037576e0150e66062c8e505614210b414160ef43550ee94350ece8c50474000238c7c11a7c35608f4122097002100200085930014000c0a616100056f941d016441571634155162c1541624153161c152163c15600140a72c4c0a32c3c0a230bc35b6fa826b43541b1439c1b4438013943601384340111432805a78340f9787c1c5786017878401757820096780804e4c240834c6c0764c501ba4c301b84c1005b4bf80637c9c14b7ce40ff7cc82ce7ca82cd7c880997c700d70d4000466d810c0d4c0bd48001c066900b273c839f04780021ab41d847b828c047428b432011008e0009780028d6204037621c127623c254625c25c048400e30c400b5d940dd5db41dc5db80545dc41235dd424a5df424f5e081df30841819eac09b479001508dc06561fc05e4bf003a399818b23941587c682990d5c035001c011164c0002c540079a440be508c3c250d43b350b83c850983c450783c150603be0d543ba08ec17da31411d000199b35248e31f0469f08f0122095000204740f2047c04d478804a47b401f66600bc668c0450d480040d44098048400e9eac09b5d940dd5db805450583bd50842d00d543ba0001f1a238c69f0d581220a6400908e42b808dc06508ec17d0001e0061f92fd08f028d00145870070585005058f0369654004164d00840080020591027858b09b858908b80030299668088cb1103a0b0d02ccb0b039dbe5074058d09bc005029cb13028cb0f0289bea09ad0ca01690e706d10d300f90e00d890d80d750d00435e020139e1f0715e0b013cc2e00482380024c2d06a4c2907ccc2707c9cfe0e95cf60e89cee05b42370195ce6084131b01d9307005d1fa06951f207ad1ea02852fe018d2fc00e91e20129f3903fdf2501b19b007259a808719a003f1f1c035df1a0261998006035000103530470c2b0a08c250d64c230d619a2007d9b60431cf30ab91ec0135200070011e000811d0a2d87f017988100dce66062c8e5056000700445930000b15001e69102f823b05f54350ecd4210b4142e0f214260f1141e0f054180ef94160ef43550eea8c504740005e0d77c5dd176f5db176447b91e54324d4930c0c20238c7c10d5823c04881200a30005161c01c1614014163c0da595001059340210020008164409e162c26e162422e000c0a659a02232c440e82c340b32c2c0e76f941d0163426f00140a72c4c0a32c3c0a26fa826b438013943601384340111439c284434c038432804c78601787840175782009630b801208e000930ac0cd08dc06574142b773c40b94c501ba4c301b84c1005b4bf003a480410c47b401f7cc821f7ca821d7c8809a7c680bc66dc11c668c0450d480040d4401866c41a566a41eb66840a130b408030a4091309c090309408f308c08e666404a47ec2b547cc2af47ac1bf73a0078478c0f261fc05e621c127623c254625c25c399818b2394158001c011164c0002c540079a440be08ec17d50b83c850983c450783c150583bd50d43b350842d00d543baa31411d00017835df17745dbd76c5d911e54324d4930c0c20238c7c10d5823c047428b00346a1076c6a509246a301c86a70c5869f017176b0e7577003d977801e57800e9d76703d400047f91f647b91e947946ae1ab06aa1aa01230a28053352c06e35141ce34ec1ad34f40ea34fc1ae35040eb350c10f351c0ce3534222a31411d0001e0135207c908f027e014cd4b01b8d470624d430530d410620d3f061cd3d0618d3b06147c800687c506587c1017987e0ae0d4507f0d4d088a8c504747cb07b400078012fd35207c61f087be1ef07ba1ee023c08e427d0560e671034e650628e630b90e611030e5f102ce5d1028e5b1024e591020e57101ce551018e690ef29df0eac00023943560560053352c06e351c189350c14c34ec16635142853534222a31411d0001e023520d4034f8d3c1f2423c09f0158397c2943954203399c063398c20139940ed39842923974291396c29039641b5395c28f7c940467c700d839a43bc50842d050603be000199a4bf91e4432835309ec01a1f140c11f0409d1f1c1501f0c0db1efc14e1ef40c01eec14d1ee40ac1f2c1ed0000d463510d423500d3e34f0d3a1f2023d002427a0048c2d0fd8c2b0b68c290fd4c270fd0c250fccc23,
0x1478d0d330c011d039c002047c04d048c0f504740f25db80545d9805c5d940dd00011ec47951e31a7c12003680a6000131a4c553124c3530a4c193054bf51ed432c7c61f0023c0298005161c01c1614014163c0da595001059340210020008164409e162c26e162422e000c0a659a02232c440e82c340b32c2c0e76f941d0163426f00140a72c4c0a32c3c0a26fa826b439c1b4787c2c9627019b1f081e02c54007164c000001c011438013943601384340111434c03e43201101f240bf9a440be3520053352c02035140261ef40df1ee40de351c0ce350c10f35040eb34fc1ae34f40ea34ec1ad782c09761f806578602c578402be7820067780014608d800908e403b622017508ec17d3534222a31411d000131a4c553124c3530a4c193054bf51ed432c7c61f0023c0298005161c01c1614014163c0da595001059340210020008164409e162c26e162422e000c0a659a02232c440e82c340b32c2c0e76f941d0163426f00140a72c4c0a32c3c0a26fa826b4380139436013843401117860178784017578200962c54007164c000001c011625c25d623c255621c15e439c1b4434c03e43201109a440be1f1001a35200531efc3251eec322352c0203514026787c1c562542c362343ad782c04f08e000908dc06561fc1e0351c0ce350c10f35040eb34fc1ae34f40ea34ec1ad780025c1f242531f0c0321ef41081ee407f1f2c1ed353422208ec17d00018884c693154c4930d4c293064c152fd47b50cb1f187c008f017500687c506587bf07847bb07807cb07b400061fc7c81f187c21f007bc1ee01e002ed88b0585309020d0d504fdf27052c00200219a402c800504f51ee0ab965701f164c0051cf20a085840014c2a0048591055c58d055458b0550589054c587054858f05586ad064cc2f0d4c593000000700450cb01f50c90574009054269101487c600687b901247c904187c301207bd079c7bf015c7bb01587c507a988100fd87f02118940b11888008d89c0718c31002e7ab026d76601712fe018df1c035d307005df2501b19a2007d1ec013576e015131303c1f3105ed9ae068d1f80acd77a093531b01d9f3903fd9b604312000701782077cc230a00c250a04c2707c8c2907ccc2d06a5ce6084176503751e2012999800614230f087cb07b54160ef54350ecd42d0f1d4210b414180ef80004bf4e6730808e31f0069f0d4423d047c1df00687c301207bd00b07b9030c7bf015c7bb01587c70cac7c90cb47c507a987f0211892014188a02ed888008d89c071823c08350e70a110d300e10ca0130c2e0048c2b0335d050adc7c10951cf102e531406e930c06e1304016d31b01d9201043131100b9309020d307005d1ed007df32087df2a0875f220269f3902ad9b70471f2f0145f2703f5f2501199a30114352001035100619b106959a907ad9a10284c2d0200c290244c270240c25023cc23023999901291fb0ad51f30abd1eb06fdce801e11e303c8c31002d765037576d077176e0151775092977d093d782077cc2106067ab026d1e400552fc00e9f1a0a6435700d47cb07b542e0f214260f1141e0f054350ecd42b0f194230f094210b403550ee94160ef54180ef8000666ce67238c69f048811d07ac005161c01c1614014163c0da595001059340210020008164409e162c26e162422e000c0a659a02232c440e82c340b32c2c0e76f941d0163426f00140a72c4c0a32c3c0a26fa826b43801394360138434011178602c578402be782006708d800908e427e4320110780025c1f1c2e21f240bf352020d001c011164c0002c540079a4401908ec17da31411d00027aa4c693154c4130d4c213064c152fd47e91f247a91e243990d2432cc2f1f0069f08f020d00145870070585005058f0369654004164d00840080020591027858b09b858908b80030299668088cb1103a0b0d02ccb0b039dbe5074058d09bc005029cb13028cb0f0289bea09ad0e004e50d804e10d00445e1805e1e1005d5e080259897097588f095588705787c400687bf04a47bb07907c300c87bd04207b901fd893052988b052588900ec00700445930000b15001c7c902fc7cb07b68c504740009a413154c4130d4c213064c150e643490cb4324d491f187c008e427e066d89d05e87c2006823800247c506587bf07847bd037c7bb07807b90378237051987e0a347cb07b423b05f4000780131a4bf47c81f187c008f025c00145870070585005058f0369654004164d00840080020591027858b09b858908b80030299668088cb1103a0b0d02ccb0b039dbe5074058d09bc005029cb13028cb0f0289bea09ad0e00ca10d80c8d0d0057d89605e188e05d58860259e190dc9e110da5e09024d0c8065cd4a08347c609f47c300c9e1f071588900ec23800247bf07847bd037c7bb07807b90378237051987e0a35e01097000700445930000b15001e691006423b05f40009ea931a4c5530d4c193054bf51fa47c91ea47890e643490cb3520c2f1f0069f08f020d,
0x1005df3902adf2f0145f2703f5f250118d4507f02370518d3b00d0d3f00f5e0b00b423b05f4e66062d4350ecd42b0f194230f094210b4000078012fd47b0d4b3518d423500d3c0d4c00909b81281f2027a6220023000130647b0d463510d423500d3e34f0d3a08f400909941781f1c1971f0405e000187f4c692fd4320d4b08d825d08b40009ea8e6435288e2095405335240bf351c18935141ce350c14c350418834fc18734f418634ec1851f2022da31411d353422200027aa3990d4a238822d001458501f058b009c591027858d075c58f0309656045d65400405930001668083964b045858904e058703a10d50cdd0d3010e69101050e706a10c805888e000288df00f08db00cc8d3022c8d703248dd012d9b704708d504b59a502f48d904b99ad01ec8e70eed42b0f194230f094350ecc000668999923908e20d4c009095000908dc0ba780827c35240bf350418808e40f734f4186620012634fc1871f2022d352c24a4c180ca4bfc05908f4151399418a239000a237c01e236c01d236401b235c0162354025234c01323841206688022668406b667407a666c0350d580040d4c0bc237400c9eac00104840030d4409808ec17da31411da77c3ab239c3bb50842d050783c150683bf50603be0d543ba50583bd0001f1a66611ec47948e2002424f002423902a4237070de0200e5e0b00b423b05f40004c1d2fe47b11e5352c23c09280040d4c0bc0d5c035666404a66680600d440980d543ba50583bd50603be0001f1a47951e2238c22e00687c905307c510087c108a47cb07b68c50474000350c7c61f087be1ef07ba1ee023c088c27d08f40231ef41081ee407f78041f335041b21efc12934f41ff1eec1e41f0c03278540d6624c14a78340f9622c149622403b0001e0a4c413084c192fd4788d481f182390834053352c137351c0ce350c10f34ec03434fc03d351402635342220001e0a78051e23520d4034f01f300346ab07686a707640005d9c6ae1ab06a81a906a21a8069e044400516240701614014163c0c2594c0955934021592c1164340111432805a4320110161c01c162c027163402f1644030164c2fe0001e09780de015954d49002411007cc8e4062e8c50474000399818b0560357104800039988e507cc01a1eec14d1efc14e1f2c1ed0000d4034f07c81f187c41f087c01ef07b808f41f200288e3007c8dd012c8df00f08db00cc8d903188d7038c8d503148d302299a301b1998006035000108e5056035301188e70eed4210b414160ef43550ee80007c951ed2380356078400908e403b08dc065622010861fc0df08ec17d00013064bf47bd08f01d0002423900ec237019588801fd87f037823b05f40004c192fd1ee423c07141ae39940ed9eac0859a440be35200537c702023534222000131a4c192ff4bf51e4399cd4a3518d443508d4034f8d3c34e87c600241ae012588100fc7b8006823c06b47c906147c50ffc7c30b787c10b6c7bf0fec7bd0fe47bb0fe1e0a00d07cb07b68c504740004c192ff4bf4d3b1f181b4001458501f058902b5656045d66003c458f03090d506c50df06cd64b0459e0d03e5e1707110c804402380025e000a34237019587f01787c006b859100c058d00bc58b009c587007165400410d300f9e0b06b531303c1309020df310721f2703f435200103510100357037199b00548e208b423d09e859300007c902fe69102f8d48014c23b05f542d0f1d4230f083550ee94180efa8c50474d4d08880009ea931a4c192ff4bf51e4399ce643528d463510d423500d3e34f0d3a1f1800906b8005161407c16240ad595811759800f143541b1437c1b378340f9785c1c408e000908dc1ae163c0c2592c1164320110780025c1f240bf164c0009a440be08ec17da31411d000131a4c493084bfd2fd35247c61f00590163058a161823c00241ae02b566003c458800150df06cc5850051e1705dd64d008589409650ca01687c207807bd037c7b90379e02019987e01947c902fc593000269102fa8c504740004c492ff4bf4d491f187c0164058e163058a161823700241ae00c87c207807c101787bd037c7b90379889025d87e01942360024239013c23b05f4000782d3064bf47c81f1823c06b419b627417a1f081e008e00091f2406e08f40841ef40df1ee40de08ec17da31411d000187f4c692fd352c7c61f0023605e000a237400c237c18e236c18d236411f235c14f235411e234c18c666406a239c3bb50583bd0000e603970e5a3960e5639508e423888e00d5c175003cc2e09e4123104c0009ea86ad002413900103530ed835103f19ae0cf835704819a1058d0d1025565201c10de03c566102b43550ee942d0f1d41e0f04000238458900241380010353011435108699a2010c357048199d09950cd0a8964e07550d2004165500703550ee94210b4141a0efc000238458700240e80048c2f00e0c2b0334c2d06a4c2907ccc2707c8c250a04c230a00c2109fdcf102e5ce60aac0005dbd1ec,
0x11ab400f9eac001048400330b826723941584c1c0177c9421c08ec17d399818b50b43c750ac3c6239c3bb50783c150583bd0d543ba0001ce947b11e530a88e21aa035604880da09cd1f604691eb082c11e000811d03cd76709c86af0019cfa04d90dc034d65f02185880014585005164d008458b009c587007058d00bc593000058f09b859100c1654004000807ba69100650ca01310d300e1cf108e06ad003e7ab0004121000cc2e099c0007c8dce94c4130647b11e530a88e21aa069e048820b00288df03908db03219a00269f2309cd1f604691eb082c11e000811d03cd76709c869f03691e204592fc00e9f1a02f131100b88d904b88d504b48dd012c8d703248d3022d9990951f2f01459ad01ed9a502f59a301146af00188e109bdcfa04d90dc034d65f02185880014585005164d008458b009c587007058d00bc593000058f09b859100c1654004000807ba69100650ca01310d300e1cf108e06ad003e7ab0004121000cc2e099c8e50561307005df2508708e70eed41e0f04e66062d4160ef542b0f194230f094210b4000073a51ec4794c2a23886a80d583530488116002423d09942390358237019cd470294d430248d410208d3d0204d450098d3f00f4d3b00d1e1405a1e09024de0200e5e0b00b4d4a08b4e6504e9304016e7ab0004121000c23b05f4e66062c0007c8d3104c191f747b11ea47948e2002427304446a506486a306446a106400005d9c6ae1ab06a81a7827200288df09908db09888d3022c8d703248dd012d9a301148d504b59a502f48d904b99ad01ec8e70eed42b0f194230f094210b40000666c8e423888e00d4c27108cc585005058b009c58904e058703a164d0085654004000807b858f09b85930002691010400043490cb238426f04c5cf108e0c2000486ad09e4c31002e7ab0004121000cc230238c25023cc270240c290244c2d020000073a51ec4794c2e30a86a80488267003469f01506ab07686a707646a506486a306446a1064176f02e576603cc11c000811f05086af001a7ab0004121000c00073c51ec47946ac1aa012208e00051644030163402f0001655164858e1628588161858408cc0051644030163402f162c23816142341624138161c0e85950010596c2a5594438600201ee163c26e164c000436026743383344328058434c0439a44041238000a238c232237404b237c03c236c03323640c6235c0e323540c5234c08a668c06c66a021c66782cb666804066600180d400040d4c0462394158239c3bb50842d050983c450703c050603be50583bd0d543ba0001f2573a51ec4794c2a1aa0356048821c003cc2e00486ac0444c2109fc6a508f86a308f46a108f176603cdce60aad76403c811c000811f082c69f03691ea02851e201286af0018c31002e7ab0004121000cc230238c25023cc270240c290244c2d020199800619a003f141e0f054160ef400073a51ec4794c2a238c6a80d4412208c82451aa800d1a9c2441a942431a842425db016d73bc10d43440955948070162000516140141644030163402f162c027161c01c5934021595001000201ee163c26e164c0001ab400f432804c434c0389a4401930b801230841311a8c09f73c41425dbc04d1abc00630c400b9eac0010484003308c08e309408f309c09030a409130b40800001ce947b11eb30a86a81a78122047c20b011cb1109d8b070d28b1307b8b0f09ccb0d09c8b0b0d20b0909c5bd70e2dbce0e0000400200030a8164d08c45890759655082c58509bc00700445930000b15001c58f09b80009a410d2432c00807b800516442f816342f7162c233161c231000164d164858e162058408c42a0593423200080081620005001420b1644030163402f162c027161c01c000165543490cb164858e1610008001820b011cb1307b8b0f09ccb0d09c8b0909c4b1109d8b0b0d2dbce0a85bd70e280020020005082cb0705f9654056c0070044b15001c0009a410d2432c585002026f07b9bce0a84b12011c0020020b110730005082c0090084b0f0890b0d0600b0b05fcb09072cb07072965408d964c05680070044b15001c0009a410d2432c58f09b8002047c04d048c4105db805d00011ec30a86a9048011c095400516140141644030163402f162c027163c0c259340215950010164c000592c11643280581624138161c0e8434c0439a440414320162238000a237c03c236c03323640c623540c5666804066600180d400040d4c26e350408234f4081351c0a5350c0927808039780413735282559eac00104840032394158234c08b235c0c9237404b39941147c6828e239c3bb50603be50583bd0d543ba399818b00019a24bf51ec47951e2238835600241160014589021858501f059100c058d00bc58b009c587007165e034d656045d654004058f030859300010dd095d0d506610d3038564b045a6910149893052988b052588900ed0c809747c605e07c10178238002587e0a3423d099531b01d931100b9309020d307,
0x10208d3d0204d4900f8d3f00f4d3b00d1e09024de0200e5e0b00b40004c693104c213064c152fd47b11ea47951e343550d34320d4b082c01a1f1415e1f041271efc1291f1c1981eec1e46218096624c14a622c1491ef41d01ee41c508e000908dc0671f2c1ed08ec17d0001e084c413084c193054bf50d51f207c208f01e4001035301ec35103f19ac02319a102851f601e51eb019177901c976c02206a200346ab00ac6a700a86a500d86a100c469f040976e00a4122000811f04586af001a7ab0004c2102346a90954121000cc2b018811d01e1ce9036835700899a300a03550ee942b0f1941e0f054210b4000047b11e5238c6ac04d82721a7c0545d981bd5dbc04d1abc0069eac0011aa4255048400330ac062047407873a40da00011ec47946ac047c116001035301ec35103f035700899ac02319a102859a300a08e204591f6084d1eb0461cfa04d9cef04350dc034d0d1025565f021965201c05880014585005059100c058d00bc58b009c587007164d0085654004000807b858f09b859300010d300e10ca01326910065cf102e4c2e004811c0008c2b027011f013412303d4c210365778065576e0175766021c6a80368c2d0200c290244c270240c25023cc230238c31002e7ab0004121000c3550ee942b0f1941e0f054210b4000073a51ec47940da09cd31100b9307005df2f03f9f2501b19ac032d9a2012c8dc00288d30229f2202659980060350001035309c48df09908db09888d90cc08d70cbc8d50cb999a082c8e5056035704588e109bd1eb0461cef04350d1025565201c11f6084d7780655cfa04d90dc034d65f02185880014585005164d008458b009c587007058d00bc593000058f09b859100c1654004000807ba69100650ca01310d300e0c2e0048c31002cc2d0200c25023cc290244c270240c230238c210364c2b02727ab0005cf102e411c000812303d5766021c121000c11f013576e01746a80368e66062d42b0f194210b408e70eed41e0f054160ef43550ee800073a51ec47948e2045800a237c0e4236c0c8668009a7c8c2734c4402e236412e235412d4c1c017235c0c97cbc05166b407b66940bd7c94046668c0450d480040d440402374263234c013238426f47ac11873bc10d4344095594807047d82135de019573e813643700d3597c086162000516140145934021162c027161c01c163402f164c000163c26e1644030595001000201ee9a44019432804c434c03830b801230c400b30b4080309408f30a4091309c090308c08e30840d930ac09c9eac00173c40b90470002048c0f55d980870484003047c04d5db805d1aa00da23941580d5c116239c3bb50783c1399818b50ac3c6508c3c250842d00d543ba50603be0001ce966691ec47948e2082c109239000a4bf003a237c01e236c01d236401b235c0162354025234c0137c6824f237400c6688022668406b667407a666c035666406a238426f00201ee9a44019432804c434c03830b801230c400b30b4080309408f30a4091309c090308c08e30840d930ac09c9eac00173c40b90470002048c0f55d980870484003047c04d5db805d1aa00da239c3bb399818b50842d050783c150683bf50603be50583bd0001ce947b11e5238835704582381ab42da73c00cd30a80da048c1119eac00104840030001ce947b11e51aa00da0130c2e09e50cb0c386ac003469f01706ab0ba86a70ba46a50ba06a3103c6a10b9d76703d46af0018c230238c25023cc270240c290244c2d02000009ea9ce947946a8048c11104252fc00e88e40029f1a093c8df00788db00748d9006c8d700588d500948e301808d3004c8dd00319a200899a101ad99d01e999b00d599901a8356036800807ba69100648e109bd0ca01310d300e1cf108e06ad003cc2e099e7ab0004121000ce66062c8e70eed4210b4141e0f0541a0efd4180ef94160ef400073a51ec4794c2a1aa012203681111a941921a8c1911a841901a7c1eb5d980f30470002047c11a47dc08c66b407b0d480040d44232666806023880da1abc00673e813643700d3597c086162000516140145934021162c027161c01c163402f164c000163c26e1644030595001000201ee9a44019432804c434c03873c42381ab400f9eac001048400330b8267399818b50ac3c60d543ba0001ce947b11e530a86a80d58122036800908f426508e41c408dc067351c0a5350c092350408234f4081351402634fc03d34ec034785816978240937808039782c02d47e03a447ac118352822d04700023994114047c04d478c0da5de824d5db80541a7820b4c4c0f04c4402e7cc417b7cbc0fe66b826966b00cb237000a4c1005b237c03c236c03323640c6235c0e323540c5234c08a7c880997c6809866600180d400040d4c116238426f73bc10d4344095594807073f028343780f159840ad162000516140145934021162c027161c01c163402f164c000163c26e1644030595001000201ee9a44019432804c434c03873c4238,
0x10204d4900f8d450098d3f00f4d3b00d1e0200e5e0b00b400047b11e5434cd4b1f2023d04d81f21f0c0db350408234f408135140267808039782c02d352822d1f1412b1f0412a1ef402c1ee40e239941b962480507cbc2059eac0010484003238c0de399818b000131047dd1ec47947c81f1823d037c01a1eec0ae1f1c1611f143211f043201efc31f1ee40c31ef40af1f0c048620c1731f2406f62280bb621c06861fc08408f00de4c4c0f07cc417b66b81a347e02144c4402e4c240835dec24e7cbc0fe7c9c14b437c2a866b008c66900b26f8c27847d807947b80f62c280475de41055dc41242c44130437416a435413f6f3c2092c1c17e597c18f595c07c5930014161018816241c6163c19b2c4c0cc2c3c0e62c341f02c241ef1644030163402f6f5813e59500d2000800800141894384315434410443241d85df43a65db40645d941bc47e81a54c1005b47a80a14c002934bf003a478804a66c01c97c8809966800fc7c782ca7c6809866600180d400040d4c14c43480715db8029048800f432c0442c54007164c000001c011002413930b82799a441001ab01360d5c022668c0289eac001048400373a40da1f2c1ed399818b50b43c750ac3c6508c3c250b83c850783c150683bf50583bd0d543ba50842d000011ec47948e303782591f081e01f1c1971f0405e1ef40df1ee40de625417761f806508d800908e40d61f2406e78581697850168352818708ec17da31411d00027aa4c493104bf51f947dd0c81ab423c037826d2c1c2d1000269043810d02c48b0e1624008000c1c609b05850564b07072964c056964a03080009a410ca2c48b0e164058f1630003066c15a593426c163823316240862c1c34c161407c2c4c0a32c3c0a21644030163402f162c027161c01c597816a6f6038c595813f6fa839559500d20008008001418943441045db406447a814c4398318437010543501245e083a85de00795dc00f6480410c47dc08c47bc0b266dc11c66b407b66940bd0024139001c011164c0002c540079a44100432c04473a40da43480715db8029048800f30b82799eac00104840031ab013650d43b350ac3c6508c3c200011ec47948e30d4c14c011cb130330b0f0398b0d07c0b0907bdbd608316550620b0b09d058901c0b1104c0b0709c058f05685850051bd50a916530a8dbcf082964d04f4000434d0d04328b1416480050624233162c027161c01c0001655164858e162058406202131ef41d41ee41d31f1c1ea1f240bf00027aa35286ad08f0187084c7c707a87bd07407b9071423d0718d4b06192fc00e9f1a08b91e306f176407610c80531304016d0d00919f22026976c05b99a10285307005df250119309020df2703f531100b9f2f014531b01d9f3902ad0d4049177003d8122003cc2e09e67ab0004121000c6ac04d91ef02c99a502f4e66062d41e0f054230f094350ecd42b0f194210b4000047b11ea47948e30d4c14c01bc23c01b87c80618d470294d430248d410208d3d0204d4900f8d450098d3f00f4d3b00d1e09024de0200e5e0b00b50d201c576e00a4122003cc2e09e67ab0004121000e8c504740004c693104c213064c152fd47b11ea47950d5352c6ad061819b627417a1f081e408e000908f418508dc06708ec17d0001e084c693104c213064c152fd4354d483518d443508d4034f8d3c34e87c806181f21f140c11f0409d1f0c0db1ef40c01ee40ac1f1c1030000d483518d443508d4034f8d3c34e87c808f418507807c102747c3036c7bd03007b902b07c7040c7c901bd87e05c823c0024237019c2390704d430248d4900f8d450098d3f00f4d3b00d1e09024de0006bde0200e5e0b00b4d4a05312fd082d1e2084576509010d201c576e00a4122003cc2e09e67ab0004121000c23b05f40004c693104c213064c151ec47a91e543550c81ab414c05c823c07a987f065c7c6084c7bd07507b9074c7c902fc0009ea92fc4320d4a1ab414c014cd4902fcd470624d450738d430530d410620d3f061cd3d0618d3b0614d4d088a8c5047400035287c902fc2131f1c1ea1ef41d01ee41c508f41c6352c20b43480715db802943402465db016e4788211048800f30b82799eac00104840035d94240000131a4c413084c193054bf51ec47a91e543550c81ab420b014cd4902fcd470624d450738d430530d410620d3f061cd3d0618d3b06147c8084e8c50474d4d08880009ea8d4a1f187bc1ee06ad084c01a1f0c4261f044251eec2f21f144271efc2f31f2c1ed00027aa35287c81f187bc1ee06ad084c05335242e2351c22c351422b350c22a350418434fc2e134f418334ec2e03534222a31411d0000d4a1f1c23c07a801a1f1c07e1eec2f21efc2f31ef41d41ee41d31f0c0481f141ea1f041e9621c0681f2441161fc08462701c61f2c1ed00027aa4c693054bf50d135286ad08f41c607c87c7040c7bd03007c503047b902b07c1027423c07907c904187c3012187f0974237019cd470294d430248d41,
0x10801e170711e0d03e400904e400700445930000b15001e69104012fc00e9f1a07910d201c576e00a4122003d307005df2508248e303790cb0111ce90368c2e09e67ab0004121000d309020df2703f531100b9f2f014531303c1f31072131b01d9f3902ad304016df2202699a1032035200103570804351006199900cd4160ef43550ee941e0f04e66062d4350ecd42d0f1d42b0f194230f0800047b11e5352c8db1ab458e08e412d001035301ec35100619ac04b999903183550ee942b0f194160ef4000236435603180040d4c0450d4401866880c966640e30d543ba50842d050583bd00008d70d580e3001035302f435100619a404b599903143550ee94230f094160ef4000235435603140040d4c2710d440186668013666408a23941580d543ba50583bd00008e223808d30d5820a00288dd012c8e101608df00f08db00cc8d903188d7038c8d503148d302299a301b199a01019980060350001035301188e505608e70eed4210b414180ef94160ef43550ee80007c950ca2388356082424a08f41d8352822d4c181f039941b67c740634bfc1ef238c0de432c04473a40da43480715db8029048800f30b82799eac0010484003399818b00011ec47946ad0d5c20107488e00028e630a548e50329f2508108dd003199901a88d3004d99b00d48d5009599d01e88d700599a101ac8d9006c8db00748df00799a200888e70eece66062d4210b4141e0f0541a0efd4180ef94160ef40004c190d3238835707c01d2238000a398c20123940597c70202237400c666406a234c013666c0352354025667407a235c016668406b236401b236c01d237c01e6688022239c3bb399818b50842d050783c150683bf50603be50583bd00012ff43288e20d5c1ef092930603292ff01648e400288e104bc8df00788db00748d9006c8d700588d500948d3004c8dd00319ac071d9a200899a101ad99d01e999b00d599901a8356073823d0760d4900f9e1405a1e0b00b4d4a08b4e65066d0dd0c497790ac88e303790cb0111ce903690d201c576e00a4122003cc2e09e67ab0004121000c8e70eed42b0f194210b4141e0f0541a0efd4180ef94160ef400047dd1ec47946ad07380634bfc1a57c700d808e403b666c2714c1c01723840437c94046668c0450d480040d441ef62200e11f181ce4bf003a7c681e42394158399818b50603be50842d00d543ba0001e15434d0ca352cd48238835608f01ce005df2501b130600ed9a2012c23806948dc00292fe018c8e101608df00f08db00cc8d903188d7038c8d503148d30229f1c035d99a01019980060e66062d4210b408e70eed4180ef94160ef400062250ca35208e423887c70d441ef073931100b9307005df2f03f9f2501b19ac032d9a2012c8dc00288e101608df00f08db00cc8d903188d7038c8d503148d3022999a01019980060350001035307bc8e50560e66062d42b0f194210b408e70eed4180ef94160ef43550ee800078552fd4328d4b23887c60d5823c07381ce4c4402e4c1c0177cbc0517c94046399818b50ac3c650842d00001e154bf4d4b1f1835308f01ef00288df00f08db00cc8d904b88d504b48e1010c8dd012c8d703248d3022d99802f19ad01ed9a502f59a30114352001035102608e505608e70eed4160ef542b0f194230f094210b403550ee80007c690d3238835607901361f2406f43480715db8029048800f30b82799eac001048400300011ec4794d4b1ab423d07601e01f0c1e61f0405e624c2c061f806508d80091ef41d01ee41c51f2406e08e40d608ec17da31411d0001e154c413064bf4d4b1f1823c073800908dc0d508f4103620412508ec17d00012ff4328d481f1c2380694058238000a23740cb237c03c236c03323640c6235c0e323540c5234c08a66b40fe666804066600180d400040d5c1970d4c0513954203398c20139842923974291396c29039641b5395c28f239418a7cb81b97c941b77c701b6238c0de239c3bb50ac3c650603be50583bd0d543baa77c3ab00011f747b11e54328e65066c17523841d20000e623980e5c3968e583958e5423908e20d5c19704f9bd703300020020b12011c0050dfcb110730b0f0890b0d0600b0b05fcb09072cb07072964a03080070044b15001c0009a410d3432058f00200c200145910b5458d0b50b0a011cb130330b0f0398b0d09dcb090d3858b0c105870c0cb1104c0b0709c1bd60831be10a9965f0e41bcf082800400200030349655062000700445930000b15001c5850530589065c0009a410df43710d3432858e0020130011cb130d40b0f0d3cb0d09dcb1104c1be20e45be10a99bcf082800400200030a9cb0b0b4cb090b48b070b4566102b40070044b15001c0009a410df43710ca1624008065c0472c441302c2c2782c4c0cc2c3c0e62c341f02c241ef6f3c2096f882a86f5813e0008008001413d2c1c17e5930014001c0112c540070002690437d0d34328585002014c0614d470294d430248d410208d3d,
0x101152fc00e99a2010df1a07907cb07b423b05f68c50474e66062d4350ecd4210b4141e0f043550ee80009ea91ea434c8e2238435608f010004d8d4a08b50d209bce6504e90ca0161f22026599a0100350001035704108e00400353037c7c901bc8e303791eb019176c02206a200346af001a7ab00046a700a86a500d86a90954c2b018869f0408c2102346a100c46ab00ad76e00a4122000811d01e1ce90368121000c11f04586ad01c541e0f054180ef83550ee800047b11e508f40df08b4d4b04d8e65066d0d201850cb031d9a2008999b00d48e303791f601e577901c86a200346af001a7ab00046a700a86a500d86a90954c2b018869f0408c2102346a100c46ab00ad76e00a47c901bc122000811d01e1ce90368121000c11f04586ad01c48e004014210b414180ef800047b11e50d5c23d041000a237c01e236c01d236401b235c0162354025234c013237400c23941516688022668406b667407a666c035666406a0d58100238c0de239c3bb50842d050783c150683bf50603be50583bd00011ec47948e008f410001690cb07ba69101b4d4806140090995307005c00701dcd470294d430248d410208d3d0204d450098d3f00f4d3b00d1f2501b10d304d9e0200e5e0b00b59a2012cd4a08b48dc0028e6504e88df00f08db00cdf220265998006035000108d308288d903188d7038c8d503148e505608e303791eb019176c02206a200346af001a7ab00046a700a86a500d86a90954c2b018869f0408c2102346a100c46ab00ad76e00a47c901bc122000811d01e1ce90368121000c11f04586ad01c4353037ce66062d4210b408e70eed41e0f054160ef43550ee800047b11e5238035608f410004d90d20280d4a08b47c6037d888008ce6506e531100b9307005df2f0145f2501188e303791f601e577901c86a200346af001a7ab00046a700a86a500d86a90954c2b018869f0408c2102346a100c46ab00ad76e00a47c901bc122000811d01e1ce90368121000c11f04586ad01c4e66062d42b0f194210b4000047b11e50d4c23d037c00a237c0e4236c0c8237404b668009a668c0450d480040d440997c8c13a399022d352c1d808f0124234c20a238412d47ac0645db010443401890010008000c14c163c12e23640c6235c0e323540c523941580d5c20143701055de007947dc1ce43480715db8029048800f432c0442c54007164c000001c011002413930b82799a441009eac001048400373a40da238c0de239c3bb50783c150842d00d543ba00011ec47946ad01c40040d4c0450d440406688043666c0580d543ba50842d050603be00010d343288e10d5812d00288dd05688d308288e303788e505608d503148d7038c8d9031835708048db04b458f04ba691040000904e50cb0111ce903690d201c576e00a4122003cc2e09e67ab0004121000c8df04908e70eec00047b11e523806ad08f01240801e0d03e51ee03d823800257710490237019d0d50619304016d31b01d931100b9309020df220269f3902adf2f0145f2703f4352001035100619a1039199900f12fc00e9f1a0791307005df2508248e303783570805e09024cd4a061d1eb019176c04110d00624b15001c00400200070044003053059300010dc041577801e51f7073858f04ba691040000904e50cb0111ce903690d201c576e00a4122003cc2e09e67ab0004121000c23b05f4e66062d41e0f054350ecd42b0f194230f083550ee94160ef400047b11e5237c6ad08f01240801e0d03e51ee03d823800257710490237019d0d5061931b01d931100b9309020d304016df3903fdf2f03f9f27052df220264350001035309c59b6069d9ac032d9a4068199a098c8e505612fc00e9f1a0791307005df2508248e303783570805e09024cd4a061d1eb019176c04110d00624b15001c00400200070044003053059300010dc041577801e51f7073858f04ba691040000904e50cb0111ce903690d201c576e00a4122003cc2e09e67ab0004121000c23b05f4e66062d4350ecd42b0f194230f0941e0f043550ee800047b11e523808dd1ab423c05682331624086161418f162c027161c01c597816a59500d200010dd434c592163800305302076f3434700080082c48047001413d43200c22c441cc2c3c2242c341802c2c17f2c241cb2c1c1ca593015a001c0112c540070002690434d0ca163c00804b82331624086161418f162c027161c01c597816a59500d20008008001418943441045db406447a8093782006708d800908e412d0024139001c011164c0002c540079a44100432c04473a40da43480715db802943701055de0079048800f30b827947dc1ce35281879eac00104840034c1005b7c8809a66840c80d480040d5c2010d44018666403308ec17d50583bd0d543ba50783c1399818b00011ec47948db1ab458e08f012d02b458806216600a9d6540348002002000506250d1041176d019058505311ea06190de09390d4049177a085177003d91f905a51ef,
0x14324261002412066b01c7668406b666c035666406a0d580040d4406c7c900174c180de43480610d4c04566880df2c54007164c000001c0119a4404150ac3c650783c150603be50583bd0d543ba50842d0399818b00011ec23888e1037801a1f241281f140421f040241efc0571eec0561f1c1031f0c0db1ef40c01ee40ac622002308f01044bf80634bf003a7c700d77c680980d400da780c075479407134ec03434fc03d3514026352403e782c02d352822d9eac001048400339940de434806166880df1f2c1ed399818b50603be50583bd000130647b08e223840de00687c703847c300c87c501547c100dc7bf01d07bb01cd88900ed88001387bd07407b9071423800247c901b823701987cb07b423b05f68c5047400078093064bfd2fd434cd4b08f010400687b901fc7c704947c501547c100dc7bd03807c307987bf04a47bb079588900ed8800139893052823800247c901b823d0408d4106c8d3d0db1e15037c237019931100b90dd09a12fe09edf2f01459ad01ec35200103510101307005d99b0161f2508250cb09bd0d3010c3570089e0b00b5e0301d51e501c4d4a08b67ab0004121000ce6503787cb07b423b05f68c50474e66062d42b0f183550ee94180ef94210b4000066891ec23888e1037c01a1f1c0a01f241281f140421f040241efc14e1eec14d1f0c0db1ef40c01ee40ac622002334ec03434fc03d35140261f2c1ed0001e0a4c191ec4348d4034f023d040801a1f241281efc0571eec0561f140c11f0409d1f0c0db1ef40c01ee40ac62200231f1c1a508f000908e40d63524370351c36f350c36e34ec03434fc03d35140261f2c1ed08ec17d0001e1578293104c192ff47b10dc4328236037c05866680d8432c26f0d48004434c0430d5c022668c0da4c1c0170d440d77c941b77c740ed479407150603be0d543ba50842d0399818b00011ec39948e223840de07c035600110d2018435301143550ee94210b40000668d30623888e10d400da031c8e000290ca066c8e50628e6408b4d4b037c8df00788db00748d9006c8d700588d500948d3004c8dd00319a200899a101ad99d01e999b00d599901a835604111f601e577901c86a200346ab00ac6a700a86a500d86a100c469f040976e00a4122000811f04586ad01c48e303786a9095411d01e0c2b0188c210235ce903686af001a7ab0004121000c8e70eee9df0ead4210b4141e0f0541a0efd4180ef94160ef400047b11e501c424a4c180ca4bfc059239000a2384136238c0de08f40df237400c666406a234c013666c0352354025667407a235c016668406b236401b236c01d237c01e66880220d58104239c3bb50842d050783c150683bf50603be50583bd00011ec4794d4b037c24a4c181f04bfc1ef4348061432c0c7238c0de08f40df666c03566880220d5810450842d050603be00011ec4794d4b23841360df50dc04bce6207488e000288e5068931100b99ac071c8dd003199901a88d3004d99b00d48d5009599d01e88d700599a101ac8d9006c8db00748df00799a200888e70eece66062d4210b4141e0f0541a0efd4180ef94160ef542b0f180007cb88e20d5c12400288df03908db03219a00269f23016d305019c2360024239035931100b88dd012df2f01459a3011435200103510491e09024de1405a0d4a08b4e6504d88d308288e104108d903188d7038c8d503148e505608e303791eb019176c02211f601e577901c86a200346af001a7ab00046a700a86a500d86a90954c2b018869f0408c2102346a100c46ab00ad76e00a4122000811d01e1ce90368121000c11f04586ad01c423d037c8e70eed41e0f04e66062c23b05f542b0f194210b403550ee800047b11e50d58104001035102643530145f2304e9f2e06e43550ee941e0f0542b0f1800047dd1ea399435604d802e4c400d67cbc0fe08e000966b00cb08dc067237000a4c1005b237c03c236c0337c880996660018399818b50ac3c608ec17d239c3bb50783c150583bd0001e1578208e423888e023608d623508d20d4423c049001a1ee42581f140551f040371ef40e01f0c1e61efc1291eec1e5625417762000d5624c2c01f1c1a508d800908e40d64bf80634c4c0f04c4402e7c700d87cc41c87cbc051352405a0d480041f2406e7858169785016878080390d44040352822d666c058399419b432c26f434c100238c0de47ac0645db008847d80795de407247e02145dec3131a8800d1abc0069eac0011a9c02a1a940361aa425530ac0621a7c102308408d1a840311aac02b5db80290488002047407873a40da0484003047c1161ab407108f40df1f2c1ed08ec17d399818b50603be50b43c750ac3c60d543baa31411d00011ec47948e10d5810400687c505787c1049c7bf09807bb097c7c703847c300c9886025989d05e988900ec2380024237019c7c901b9e09024c7bd07407b9071531b01d8d4a08b5307005df3903fce6504e9304016df2501b19b60745f2202643500010353,
0x150603be50c43c950ac3c6508c3c20d543ba50842d000011ec43488e20278005161c2391624086164430016342ff162c237161407c59902aa59780d3595811700201ee163c26e438c25e43742574354198432812562642c8624c14a622c149620004e08e000908f4102350418434f4183164c0009a4406d001c077782c02d08dc066780c075479407108ec17da31411d00013164c413084c192ff47b10d2352c7c704e800a237c03c236c033234c08b235c0c9237404b239415823540c523640c60d5c022239c3bb50842d000019a266648e223800c9001458708e458902b458b08dc58501f0591027858d075d6640aa966003c5656045d668083800807b858f09b90e309790df09690d506610e70cb10ca04958990b218950b0d88b052589d05e98800138238002423d0408d410610d3d060c7c60568237019931b01d9317081931303c1309020de0301d5e0b00b5f3903fdf350ee1f3105edf27052cd4a08b59b6069d9b20d099ae09a59a40680e6503b52fe018d2fc00e88dc0029f1c035df1a02608d3082835000108d7038c35704e88e5032835301148df00788db00748d9006c8d5067e7ab0004121000d1e501c48e10378e55080ce590dece5f0a51f2508113070414593000269101b400701dc23b05f68c50474e66062d4350ecd4310f2542d0f1d4230f088e70eed4180ef94160ef43550ee94210b40000668d1ec43488e2027801a1f241281f140421f040241efc0571eec0561f0c0db1ef40c01ee40ac622002308f015a780c075479407134ec03434fc03d3514026782c02d1f2c1ed00013064bfd2fd47b0d4b1f1815a00687c300c87c501547c100dc7bf01d07bb01cd88900ed88001387bd07407b9071423800247c901b823701987cb07b423b05f68c5047400078093064bfd2fd352c7c608f015a00288dd08bc8d7053c8d306308e70eec0003978e5839508e423888e023788da23608d40d5c13a00687c702807c501087c100907bd096c7bf03107b9078c7bb02b87c3012188808618970b1d88f03e98850af188303e187f05c423800247c901b9315069930d0395303067530102c12fd042423d05448e400288d700588d3004c8dd00319b108819a908799a101ad99f086d99d01e999b00d599901a835600110d3041435101b08df00788db00748d9006c8d5067d9a204d8237070de0b00b4d4a08b4e6506dc3530119f24005e7ab0004121000c8e103787cb07b423b05f68c504748e70eed42e0f214260f1141e0f0541c0f0141a0efd4180ef94160ef43550ee94210b40e66062c0004c1d1ec238810500288df00f08db00cd998006035000108d903188d503148e50cd835700888dd012c8d703248d3022c3530119f24005c8e70eed4160ef43550ee94210b40e66062c000668930723888e004d801230ac09c308c1cd1aa000d1a84168309c35a30bc13530b41fb30a41fa30941f830841f61a9424973c839e73e81455dc01440470002047c15a1ab41051aac1de1a9c1dd1a8c0721a7c1945de013a048c13647b816778303ac622c161435413f595c07c161018847d80b416241c678501762c4c0cc2c3c0e6624c05f6f5813e59500d243740df0008008163c12e002411600141892c54007164c000001c01143841e8434407e432c07d9a440521f1801a1f140421f040241ef425b1efc0c447cc36a1ee41e31eec0ae479c1b01f0c048478c1af621c217622021862040f7625c2c7623c0fa78442bf62142bc620c0f8781421661fc17178041c108e00091f2406e4c2010b4c541a64c340e54c140b14c0c19d4c040b04bfc0594bf410908f4151239000a4c40205235c016234c013237400c7cb812466c422066a421e66902cc668406b667c21b667407a666c035666406a0d580040d4406c237c01e236c01d236401b235419f1abc00630c400b23840de0d4c04608dc1c3782c02d352822d9eac001048400339941b77c900171f2c1ed08ec17da31411d239c3bb399818b50b83c850983c4508c3c250783c150703c050683bf50603be50583bd0d543ba50842d000019a34c1d1ec434c8e2041435630a801273ac39b308c3e55da015c30c400b00027aa4798c2e30b0c283098c2430806a1048811d05a000d1a9424b1a8415c1aa405d5dd42b05da41be5dbc04d1abc0069eac001048400300011f247b11e61ab06aa1a986a21a7811f0568012309c35c308c35530b41fb30a41fa30bc03830ac0cd30941ac308413173dc3a173ac39c73e817073c41420478002047411930c400b9eac0010484003000177847dd1f247b11e6434c12204e800d1a7c0dd1aa41951ab41931aac1da1a9c1d91a941921a8c1911a841905d902115de42b25d981411abc0069eac0010484003479407100011f747b11e2432812304d8231163c23616241d6161415b593038259541bb00010d3432859200241160530002002058f04b8007004459300000009a410dd434d0ca0020004037c008000c14c0014189163c0c2437012f434419e432c0c7,
0x10f1000066a4357073021d50983c40001f2a66a0353072c2cd50983c40001f2a0d441ca0ed14250f0c0007ca59a70d441c40b314230f08000669035706e80fd508c3c20001f270d4c0fd02f54230f08000669435302f414b508c3c20001f276694351052c02250842d000019a20d5c02201194210b400007c94353011804550842d000019a30d4c04501b14210b400007c959a30d4406c01ad41e0f04000668435701ac09a50783c10001f226680353026809950783c10001f220d4409903f141e0f04000668035103f021b50703c0000199f0d5c1b90b2d41c0f00000667835106e007a50683bf000199d0d5c07a0ec941a0efc0007c7999c0d4c1b70b2941a0efc0007c78351069c21a50683bf000199c0d4419b00d54180ef8000666c35700d40d850603be0001f1c666835303600d750603be0001f1c0d440d701014180ef80006668351010006a50583bd00019990d5c06a02f14160ef40007c699980d4c0bc02614160ef40007c68351026001850583bd00019980d4401801d8e66062c0007ce131b01d837e399818b0001f364c641980818e66062c0007cd131706541ba399818b0001f334c5019203c0e66062c0007cc131303c002e399818b0001f2e4c4402e0814e66062c0007cbd31006441b8399818b0001f2b4c301900df0e66062c0007ca130b0618083399818b0001f264c24083005ce66062c0007c91307005c204399818b0001f254c18180016ce66062c0007c8d304016c293399818b0001f1f4c0017f0808e66062c0007c712ff05f4063399818b0001f1d4bf80630a38e66062c0007c692fd05e803a399818b0001f1b4bf003a014cd4d08880003528d483518d443508d4034f8d3c34e805300288e70eec00023908e223808de23708da23608d623508d2002801a1f2c1ed00007c81f187c41f087c01ef87bc1ee87b800680040d543ba00003560d48350001000908ec17d000023c08e0236002400204740e7048c1bc478814a5db805d5d9012130c400b9eac001048400300011ec434cd4a1aa411e05281f335040eb34f40ea352403e780025c782c1ad4bf003a7c680bc666404a4c1c0177c940464c6c0767ce40ab0d480040d5c022668c0280d44040666c0154794071238809e08f41051f1c0b91eec4211ee44201ef44221efc4231f042f19eac00104840031f240bf399818b50583bd50603be0d543ba50842d050d43b300011ec47890d335286a9052801a1f0c0891f14042620403f62200234c1c0177c940464bf80637c700d80d480040d5c022668c0280d44040666c0154794071238809e1f2c1ed50603be0d543ba50842d0399818b00011ec1f207c61f007be1ef07ba1ee023d041401230bc03830b416573c40b973b811830ac09c0470002048c06430a4227309c2263094182308c1cd30840d95db805d5db01221aa0168047c14a1ab410547a80a1668009a7c8c05b4c14068621807e434018900100df437005f432c07d6248050620403f00242652c54007164c00008f01ea351c22c351422b350c22a350418434fc2e134f418334ec2e09a4405230c400b9eac00104840034c1c0177c940464c4402e7cbc0514bf80637c700d80d480040d5c022668c0280d44040666c0154794071238809e50783c1399818ba31411d50603be0d543ba50842d050ac3c600011ec434cd4a1f1c0b90048c2f00e0c2b0335cf102e4c25089576e027cc2d0594c2906a8c2707d4c2307d0c210d5c6a20379cee046176c06fc11c000812301e46af0018c31002e7ab0004121000c11f052800047b11eb434c6ac1aa01680048c2d0594c2906a9cee05b576d0378c2707e4c2307dcc2f00e0c2b0334c2506b0c2104c46a901746a3027dcfb0469cf1050976f01346af0018c31002e7ab0004121000d1f702319ad01ec352001035700899a300a0351010199b00551e501c48e202794180ef83550ee94210b4142b0f1800047b11eb434c6ac047c14a0504122003d767064cc2e09e67ab0004121000d1e501c400047b10ca1ab4105065069e09c977801e576605046af001a7ab0004121000d1f702319ad01ec352001035700899a300a0351010199b00551e501c48e202794180ef83550ee94210b4142b0f1800047b06ac1aa012301e400d1aac2451a9c2441a942431a842421a7c1dc000176d1ab86ac1aa06a2037822d352c14a39940ed7c701490d5c1f0434809e4c1c10523840de9eac0010484003479407100011ec238809e040c7c6056823c0410d4900f9e0301d5e0b00b51e501c52fc00e9f1a07912fe018df1c05248e1037835707c130704150d20278e66062c00047b0d4b238814a036199b09c43520010351035c8e505614180ef83550ee80007c708e22380356052413a1f1815a352822d4bf003a39940ed7c680bc4bf80634c5c2064c4402e4c240837c700d8666c2717cd42cf7cbc0517c9c0fd0d480040d4401866640c923941580d5c022668c09e9eac0010484003479407123840de4c1c105399818b50583bd,
0x102787c902fc7c707a8d4b00a400078091ec08f002d06bd1e20129e01070599802f02380025f1b00e823d04092fd0568d4106c8d3d07fc23701987c704e9e1502d1e0d059de0301d5e0b00b5307005df2501191ef02c99a502f5309020df2703f51f702319ad01ed31100b9f2f01453170655f3507652fe018df1c0360352001035700899a300a0351010199b00551e501c48e202790d3000c00047b0d4b00a41281f20185622002308f000908e41c1351c0ce350c10f78001af478804a66600bc7c6c03a4bf402935041b234f41ff08dc066352403e351402634fc03d34ec03478540b47834167780c075782c02d35280034c1c0177c9404647bc0b266940bd47dc08c66b407b4bf80637c700d80d480040d5c022668c0280d44040666c0154794071238809e00011ec434c003040c23c04107c60569307005df2501192fe018df1c0360352001035700899a300a0351010199b00548e20279e0301d51e501c4d4900f9e0b00b4d4a000c0004bf51ec434c0290048c2d0b64c290b606aa00346a701946a509306a10920c2707e4c2307dcc2f00e0c2b0334c2506b0c2104c412300a46a901746a3027c69f01517790ac57710849cfb0469cf1050976f013411e01e46ad06b87c702e46af0018c31002e7ab0004121000d1ef02c99a502f51f702319ad01ec352001035700899a300a0351010199b00551e501c48e2027800047b10d3352800306a5ce60840c2c00491e20194c290b587b9107976508fcc31002c7c902fc12300a4c2104c4c2506b0c2b0334c2f00e1cf10508c2307dcc2707e5cfb04687bd039c6ad06ba7ab0004121000c7c702e469f01506a3027c6a9017576f01346a1092177108491ef02c99a502f46a509317790ac51f702319ad01ec352001035700899a300a0351010199b00551e501c48e2027811e01e400047b10d335286a7019400d1aac4241a9c41f1abc0061f240bf00027aa35287bd1ab06a81a906a21a8069e039c06808f01d062180af1ef00651ee41d34bf003a7c680bc666404a478c0e74c1005b7c8809a047000266840a1048c07947ac1681aa414a4c1c0177c940460d480040d5c022668c0280d44040666c0154794071238809e1ab41ae9eac00104840031f1c0b900011ec434cd4a0478079071423d00fd8800125307005df2501192fe018df1c0360352001035700899a300a0351010199b00551e501c48e202780004bf51ec1ee41d300346ab0c346a708fc6a508f86a108f06a3027c69f015176403c976f039c6af0018c31002e7ab0004121000c00047b11e3434c6ac1aa011d039c03e352020d782c1ad08e000908f402308dc065622402461fc05e1f001d34bf003a7c680bc666404a4c1c0177c940464c240837c9c0fd4c4402e7cbc0510d480040d5c022668c0280d44040666c0154794071238809e1f240bf1f1c0b900011ec47890d335287bc1ee006507ccd4103acd3d03a8d4900f9e000971e0b06b423d0415307005df25011931b01d9f3902ac7c902fc7c702e52fc00e9f1a02f0352001035700899a300a0351010199b00551e501c599901288e2027800047b11e2434cd4a1f007bc1ee01d304147bf015c7bb0159888008d307005df250118352001035700899a300a0351010199b00551e501c48e2027800047b07c81f187c01ef07b808f410500346a308f469f03746a100c46a500d86a700a86ab00ac0005dbd7651ab86ac1aa00dd084c7bd07507b9074c7c902fc0009ea8d4a1f186ad06b81ae399818b000131a4c192ff4bf51e43528d463510d423500d3e34f0d3a1f18009062c1df399818b00012fd30808e31f0069f0d4423d047c1df07ace66062c000666c8e31a7c12204741eb062a9df0eac00039948e506282e4a77c3ab0000e63239421110169df0eac000398c8e3047406ea31411d0000d4b1f2423c01b8184a31411d0000d411f1c184060e8c5047400034f47c7060c404a31411d0000d471f1423c0838401a31411d0000d411f1420b10028c5047400034f47c5081c2dfa31411d0000d451f0c23c08183fea31411d0000d411f0c2050ff68c5047400034f47c308102dea31411d0000d3b1f0c20308a68c50474000350c7c108f02020b768c5047400035047c108042dca31411d0000d3d1f042000fea8c5047400034f47bd07b43f7a31411d0000d3b1ee423c079822150d43b300019b60d5c1dc02ad4350ecc0007ce435302ac11c50d43b300019b70d4c11c03fd4350ecc0007ce59b70d440ff0ee54330f280007cdd9b50d441da0b3d4310f240007cd4353076422050b83c800019b10d5c1d8087d42e0f200007cc99b00d4c1d70b3942e0f200007cc835107481c950b83c800019b00d441c90edd42d0f1c00066b835707441c850b43c70001f310d4c1c805ed42d0f1c0007cc59af0d4417b071d42b0f1800066b0357071c05150ac3c60001f2f0d4c05101ed42b0f1800066b435301ec0fe50ac3c60001f2f66b435103f83b550a03c500019ab0d5c1ce0879426,
0x10134e6103bce5d03b8e5b02d8e5702d5f2402508e50628e6408b45930000b15001e7ab02151ec000c0009a40d4a2388065010d0d209bd9a301b08e0078435000110ca082435301191ec000c0007c948e20d5804d00a000905407c600687c501087c100907b90125888008d88100fd307005d2fe018df2501b1f1c035c3500010357013435301159a2007c7c902fc7bd00b67ab02151ec000c0009a40d4a238c7c21ef87ba08f402800a000905407c600687c506587c101787b901fd87e05c988905212fd05e93060601f1b0451f2402511e30670e64037199901a87c902fc7bd00b67ab02151ec000c0009a40d4a238c7c21ef87ba0d5c23d01340dc238822d0d580040d4c05139940940d440997cb802e7c941807c8c05b4c400504c1c1484c14068624c02c622010862180af47b000300027aa35287bd08f402d03b51e50180e64037199b00d435607848e101859a2007c8e200b5f1c05f52fe0ae588104950cb07b90d303858890521f24005d30600a11ec000c0009a40d4a1f1c7c008f400800a01ef0d582090001f254bfd0ca238802d050c122003d76e091cc2e09e46ac00a06a900b51ff0d0d1ef02c99b507699a5052df360661f26020d3180ec130802ed89b0ca588b05851f9068d0e50e510d504fd1f702319af05ed6670c2565701f19ad03f9f3003c05840621f2e00b93120b10589071931001418950c98b130330b0f0399893017d0df04c1bd604f965403490dd037c0020020005062458f03090e107a10d101f90cb01f50c9057589705e588701a188100fd87f02113140649304016d2fe018d1e400552fc00e91e20129f320749f220265f1c035d99a0101f1a026199800603500010353011435703719a2007c8e208b50d20280e650251888008df25060000700445930000b15001e7ab02151ec000c0009a4130635287c71f0023d00200280048c2f0130c2d0201ce801e011c0008c2b027011f084812306f0c29089cc270898c250608c230734c2103657700c3d76404841210038c31002c0009ea91ee47951e343286a900b4002047c1df04741eb30841811a78272048c0f55d98028048400e1abc0064bf003a7c680984790015666804047a033566781b800027aa47f91f847d91ee43288e31f006ac1aa035108f40280048c210d80c290244c270240c25023cc230238c2b0d7cc2f0130c2d0201cfd0ad1cfb0469ce806f411e00081230a286ab00a011d03cc12100386af0018c31002c0009ea976647f91f847d91ee47a51e543286ac1aa00280048c290b58c270fb4c250fb0c230facc210fa8c31002c0009ea8c2e30b0c2a1a9c12200a404c30b801273a01bd30b42d90478002048c0f630ac3f030a42d8309c3ef30942d7308c3ee30842285dc4310048400e30c400b04740f300027aa5d991ee47950ca1aac02804147bd00b07b901247c702807c10091892014188100fd888008c23c00b47c902fcd4b00a50d3000d2fe018d31100b9307005df1c0361f2f0145f25011835200103510100357008999b00559a300a08e202791e501c400047b0003062c00807b92fc01950ca0168d48014cd450218d3b01e47c501547c100dc7bf01d07bd03807bb01cd880035423600242390134d470294d430248d410208d3f07f4d3d0205e0200b47c707a9307005df25011931b01d9f3902ad2fe018df1c0360352001035700899a300a0351010199b00551e501c48e2027a69101b400701dd0d3000c7c902fcd4b00a400047b023c00b407f1ee001a62240971f0c20678280264c1c0177c940461f240bf1f1c1ea352c0291eec0731ef40e01efc0741f040371f1405562000d54bf80637c700d80d480040d5c022668c0280d44040666c0154794071238809e08d800908e404d780802d00011ec351423c021801a1ee41e61f0c2030000d3b1f207c61f107c01ef87bc1ee823c01e401a1ee42581f0c048625417761fc3a978581b3780036443780f1432020859840ad592c230162000516140141644030163402f162c027161c01c5934021595001000201ee163c26e432805a4c4c0f07cc41c8164c0009a4406d001c077434c0031f240bf1f1c1ea352c0291eec0731ef40e01efc0741f040371f1405562000d54bf80637c700d80d480040d5c022668c0280d44040666c0154794071238809e08d800908e404d780802d00012fc47b0d4908f00650620589021858501f1654004165e034d656045c00807b858f09b90dd0dc50d506c50ca0168d48014cd450098d3b00d1e150359e0d03e5e0b013d307005df250119309020df2703f531100b9f2f0144352001035700899a300a0351010199b00551e501c48e20278593000269101b400701dd0d3000cd4b00a4d3d0204d3f07f4d410208d430248d470294000780d1ec08e404d00687c300c87b901fc7c501547c100dc7bf01d07bd03807bb01cd88900ed880013823800242370199307005df2501192fe018df1c0360352001035700899a300a0351010199b00551e501c48e2,
0x17c9404d238c02d4c6c0767ce40ab1f1c04a1ee40c362280bb4c240837c9c0fd1f140c1351c0d11f0409d350c0ec782802035280281ef402c62480504c4402e7cbc0510d480040d4401847b000300019984c111e40d5823d0230005163c23b162423a16442fd16342fb162c2fa161c23516142f959a439659483870001beb43990d11648003024c0311a8000d1aac02b1a9c02a1a942511a8c2501aa40871a7c05c5db816f5df42155d9c0b7047800204740b873c40a41ab400f30b808c048400e1abc00647b000300027aa47e91f747ad1e447890d2048808c02306ad09e40009ea91fa47dd1eb47911e230b812202300b873c40e9047000230b0012047c20f30ac09c30a4227309c2263094182308c1cd30840d95d901211aa0071048400e30c400b47b000300027aa47e91f747ad1e44788c2e1ab012202300721a880de5de01195db01bf0470002047c0861aac02b1a9c02a1a940361a840315db8071048400e1abc00600027aa47e91f747ad1e430b86ac1aa012201c400d1a8c2501a7c05c5df42155d9c0b700011fa47906ae1ab06aa1aa06a61a906a0047c0860048c250d84c2d0594c2906a8c2707d4c2307d0c2b0188c210235cff0ad9cee05b5ce903d011e000976d037811d02a06a3027c12100386af0018c31002d1ec000c0009ea976e47e91eb4790c2e1ab06a8048807100288df03908db03219a00269f23016d30501a188601f90d0062400400210cb01f4003053188100fd0dc017d2fe018d8920141f1c052531100b88e1010c8d3022df2f01459a30114352001035100608dd0031999012858f03090c9057587f02112fc00e9f1a0790b15001c593000000700450d20280009054269101488e505608d503148d7038c8d90319888008d307005df2501348e300b40001f1c35608f404a037c00506250dc017d0d101f9892014188701a131100b9304016df2f03f9f2202650cb01f4350001188100fc35301152fe018d9ac032d9a20325f1c05248dc00288e105888df00f08db00cc8d302288e505608d503148d7038c8d9031800905405930000b15001e69101490c9057587f02112fc00e9f1a07910d20281888008d307005df2501348e300b400066647c70d5823d012836643341e235201031f1801a1ef40af1ee40491f241061f0c048621c068620c17378101b0620403f61fc0844c1005b4c0017f47982664bf80634bf003a478804a7c880997c781a7667019b7c700d77c6809866600180d400040d5c02d0d4c045668801f1eec14d34f40cf1efc14e35040d01f0409d350c0ec1f140c1351c0d17828020352802847b000300008e308f402d07b90ca04950d30386691014800909e87c607807c9094c7bd03007b902b18800ae47c3036d87e05c98890520d3f07f8d3b05992ff05f4d4507f12fd05e93060601e09024de0301d5f1d03b5e0104ddf1b0451f2402511eb04291e501811e30670e6403719a101ad99b00d599901a8d3d033cd410340d4703447c10274d4303b1e0a0080d4a00a11ec000c000238c35708f402d01c48e20490356001035107283530119f2f0645f2b0641f24005d3110b0530d0865306008d89204a588e0311889015c7be00687bd03007bb05347b902b0d3f07f8d3d0a18d3b05987c706107c5082c7c308147c10805e090d9de050d95e030208d4000a07c902fc000352823d00a007123881240d580040d4c0460d441a77cbc1917c900177c7c17f4c442c14c180234c0417362481e5622405662080ae1ee801a1ee40ac34ec1661f1c1831f142071f0c2041f042001ef41ed780c08134f00281efc14e1f240bf0000d4a350023d00a0079238c02d23840411f1c0529a400281eec14d1f240bf1efc14e0000d4a3500d3c08f402800288df00788db00748d9006c8d700588d500948d3004c8dd00308e505459a200899a101ad99d01e999b00d599901a835601e40003500d3c23888e01f207c608f4079001035301443510265f2e00b9f23016d310014130501a189300b188602bc7bc07c87c302247b901247c501087c1009188100fd888008d2fe018d307005df1c0525f2507851ec000c0003500d3c23888e01f207c60d5823d01e401a1ee40491f0c0481f140421f04024620403f61fc08462200234bf80634bf003a4c1c0177c700d77c680987c941e10d400040d5c0710d4c0451ef402d668801f9eac09b1f240bf1f1c05223840419a4002847b00030000d4a238c7be1ee823d00b41e01f0405e1f0c0321ee407f61f817262241484bf417a4c181807c6c1147c90094478c19c39900dc666406a47b000300008e31f207c61ef035708f407103703560010e6502503510261f250601f1b00e930705212fd021188800c987e012035301147c200a19a2007c8e201951ec000c0009a40d4a1ef87ba08f4028037c00506250dc04bc00904810d106790d201850cb031c8e000288d700588d3004c8dd00308df06388db06348d9047c8d504799ac071d9a200899a101ad99b00d599901a8356,
0x1621c0684c4402e4c240834c1005b7cbc0fe7c9c14b7c880990d4000466b00cb66901a00d4c045237000a66880c9238407b4794126048c06f9eac1013528028239415823540c5235c0e323640c6234c08a236c033237c03c6660018620403f4bf80637c70023238c02d00010d21f2435608f407b00346a301c86ab00ac6a700a86a500d86a100c46a9021c69f017177805c176e05bd76702dc11e000811d02e1cfb04d5cf102906ad003cc2e022d1f604b1892014131100b90dd09a00090951f2f01459ad01ec3520010351010199b01610cb09bd9a3018412100386af001a7ab0404d4a00a08e50561998006000701dc12301bd1e5049988100fd2fe018df1c008c8e300b51ec000c00043488e11f2435608f407b0020003024c005029dbea09ad0e006919b0075df33064931505e50d0058d89606699a002691fa01c5f23016c6a9021d30501a176702dd886058011e00091ea02b011d02886ad09e4121003a7ab0404d4a00a05930000b15001e69101b412301bd0e706a19b704711ee066588a02ed309020df2703f51f604b1892014131100b9f2f01440004790c2e23847c90d4c23d0020006022c05866680d8432c26f0d4800423801490d440d70001f1c43488e20d5802309bd0d3010d0ca01608e0052599a0361f1d018d2ff00fd88004991e4022c7c807c87c301207bd00b07b9030d87f05e1892014188a02ed2fc00e931b01d931100b9309020df1a02f1f3902adf2f0145f2703f59a3011435200103510060d3d033cd4103407c10274d4303b07c50304d470344237025de0a0080d4a00a1888008d307005df2501348e300b47c701291ec000c000666035608f401800288df0d008db0cfd9b0075df33064931505e589606691fa03086a903351f3095988f086530c0641f2a072d9a903011e7094988305cd30005fdf1e06dd99d02f48e1010d0d20291cf002c86ad003cc2e02b11eb058188701a13040230121003a7ab04048e505608d503148d7038c8d903188dd00308d3022d9a3011412301bd1e304191ee06651f604b07c807c8d3d033cd4103407c3012187f05e12fc00e9f1a02f0237025d888008d307005df2501348e300b531b01d9f3902ac7c701287b9030d88a02ed309020df2703f47c50304d4703447c10274d4303b1e0a0080d4a00a07bd00b1892014131100b9f2f0144352001035100611ec000c00066611e40d5823d022c0df00141890024116434410e432c044437013573bc16b73a414073e81450470002047c20f5db01225d980875d90121164c0002c540079a4401900011f747a91e447890d330bc6a90488120033400d1a8c0721a7c1231aac02b1a9c02a1a940361a840315de01195dc01445db80a80470002047c086048400e1abc00643480a473c00b21ab400f30b80ac47b000300027aa47e91f747c91ef47a91e647906a804880c202186ab07786a7077577805c1cfb04d50dd037c005062400904586a5092c6a105710d104390cb01117750ac176906f9cef0351ce903d05930000b15001e691006400047e91f747c91ea47991e4434cc2f1ab86ac1aa011f021800a237c33a236c339239415823540c5235c0e323640c6237400c234c08b668c0450d480040d4401800019a966608e22380356030000a237c332236c331239415823540c5235c0e323640c6237400c234c08b668c0450d480040d44018000199d66608e2238035602f400d1a940361a84031000176f1ab86ac1aa86a81a986a21a780b900346ab00ac6a700a86a500d86a100c46a302206a9021c69f017176e05bd76d05b176702dc11e000811d02e012100386af00191ec000c0009ea9cf047a91e41ab012202c800d1aac02b1a9c02a1a940361a840315db816f73c40a31a8c08830941641aa40871a7c05c30ac062308408d5db416c73bc0d45d9c0b773a40f4047800204740a21ab4279048400e1abc00630c400b47b000300027aa47dd1ef47a91e430b812202b001230b40e930a4134309c133308c1320001cf130c0c2e30a8c2430800a30270c2a00486a80034c2507e0c2107d86a301c869f048cc2d03a4c2904d0c2704ccc2304c86ab00ac6a700a86a500d86a100c5cfa051577804657700511cf002e176e02a06af0018c31002c6ad09e51ec000c0009ea91f747bcc2e048811d0288012309416430ac062308408d73bc0d473a40f400011ea4790c3030b8c2c30a0c26308811f0278005163c2fc1614159162c027164440e16342e6594c09559282081624138161c0e859500100020008000c09300140a72c4c0a32c3c0a26fa826b43801a466c01d77ccc1924c54179625819a47e808c2c54007164c000001c011434c043439c1a8432426143401639a44041238000a237c0e4236c0c847a831e668009a62183aa7c8c05b9eac101239415823540c5235c0e323640c6237400c66dc11c234c08b668c045048c06f478c10647d812c1f201f234f40cf35040d01f0c04861fc1784bf003a7c680bc08dc09762200234c1c017,
0x11eec056625c2c662480aa6228174622006908d800908e43af786028847e803f4c2010b4c541a64c0c19d4c040b04c40191239000a4c181f07cb81243528065238c03c2c4c0cc2c3c0e61644030163402f162c027161c01c6f5813e59500d2000800800141891aac1de1a9c1dd1a8c088434410e1a7c05c5de01705db416c73bc0d45d9c0b70478002047414547d802e73ec1351abc006001c0112c540071aa402d048400e667c1b966901ba66c41d8237400c666406a234c013666c0352354025667407a235c016668406b236401b236c01d237c01e66880220d58033163c12e0024116164c0009a4401943480a473c00b21ab400f1f2402808f401800027aa47a91e443710ca30bc8e0048803c00687bd00b07c705847b9078c7c30c647c501087c100907bf015c7bb015989202a988a05d18850aed8830ae988801a4236002423908590d504fde060a1de0406c165701f11e80ab51e606f8584001576a076d768057058907186a000350e10d8c6a50945cff0ad977d0854593000269100647c900a023d00600004c453094c1d3024c011fa4340d4b30bcb122c386ae1ab06aa1aa06a61a8869e164058e163058a161811f002000300fc08647ec34147cc33b479c333667407a66a41cc66c41d800011f747a91e4434cc2f238c6ae1ab06a80d5c11f00f00330d5c02e238402d47dc14573ec135437c13043740df0014189163c12e0024116434410e432c04473bc16b73a41400470002047c0b75db01225d98087164c0002c540079a4401900011ea47910d330bc6a9048812000b40040d440400d4c045666c015668801f238803347b0003000269047910d3238035600cc1044bf80634bf003a780c0757c701497c681e435280654c1c0177c941e108f401847b0003000269047910d323888e00d5803300687bf03107bb02b87c7017c7c504ac7c104a87bd00b07c302247b9012588f03e988303e189205d988103dc238002423703ede1502d1310068930d039530102c12ff07bcd4a01948e400288e307b08df00788db00748d9006c8d700588d500948d3004c8dd00319ac071d9a907319a200899a101ad99d01e999b00d599901a87c900a023d00600009a411f643710ca238035700b81d166bc33d0d5812d00010de434d0ca238402d01b8d4a02fc23d00600001f240280624004037cb15001c59300010dc04bd0d106790cb031c00904810d2018669101048e000288df00788db00748d9006c8d700588d500948d3004c8dd00308e505459ac071d9a200899a101ad99d01e999b00d599901a835600608e300b400008f401803346a80308c2e02b11fb06691f309591eb05811e709491f604b11ee066589705e588f086588701a188305cd892014188a02ed314064930c0641304016d30005fd31100b9309020df320749f2a0729f220265f1e069d1e50499f2f03f9f27052c350001188100fd9ac032d9a4068035301152fe018d1e3041812301bc8dc00299a20325f1c05247c801e48e1016187f02112fc00e9f1a07910d201448df00f08db00cc8d3022999800607c701288d903188d7038c8d503148e50560121003a7ab0404d3d033cd410341e0a0080d4a00a08e300b51ec000c0000d5823d00600a330ac09c309418230840d91aa000d1a7c08b1a8c07b1aac02b1a9c02a1a940361a840315db80a80470002047c09e30b40e930a4134309c133308c13273c00b21ab427930bc05847ac1604794126478c106048c06f1f201f21ef40af1ee4049621c068620403f43801a44c1005b43401634bf806366c01c97c8809966800fc7c700d70d400da432812d668804343201629a44041048400e1abc00630c400b9eac10134f40cf35040d01f0409d350c0ec1f140c1351c0d1782802035280284c1c0177c9404d1f1c04a66600181f0c04861fc0844bf003a7c681e4238c02d434805147b000300008e10d5823d01601f16f902a92c200472c1c17e00100082c4c2f02c3c2ee2c342ed2c2c2ec2c442ef0024021000c13c30900a3598c3055930014592c15930ac062161000573a41401624153308418116441571634155163c156162c154161c1525d9805c30c400b001c011164c0002c540071ab427900027aa9a41cf147910e1432d0c930b869f048811d022c1ab30a80a373bc16b309422530843e65db008830c400b00027aa73c51ea30b86a3048811d01ec00d1a8c0881a7c05c1aa41211aac02b1a9c02a1a940361a840315db416b5d9c1405d943985db80a80470002047c39973b810e73a004473983541ab400f048400e1abc00647b000300027aa47a91e447890d1432d0c930bc12201600510d480047cb802e0d440404c40050666c058624c02c432c26f1ef01f223800791f0c0891ee40491f2407b620403f4bf80637c7002334f40cf35040d01f0409d350c0ec1f140c1351c0d178280203528028238c02d1f1c04a47b000300010d20d5823d01440b273c40a41ab400f30b80ac47d812c47b819947ac160624805062280bb,
0x135247c508e403307807c101787c900a000061fc7c61f087bc1ee0030078187e0a347c10809e01043c7c900a023d00600004bf4d431f187c21ef07b800bc110595001000201ee432805a3520053351c0a5350c092350408234f408178200677800146780806600026904c152ff4bf50d23528d4434f8d3a08dc027001458901c0585005059100c058d00bc58b009c5870071653025564d008565400410d0057c58f09b800807b988607090ca069423600247c606b4d49044c239013c593000023d00607c900a00009a41e0b4c193054bfd2fd434801c0721f3003c0352001131205dc3510265e1605a5f23016d1f80ad13050709cfc0a0d8940969887057d0de03c50d1025566102b565201c05880014585005059100c058d00bc58b009c587007164d0085654004058f09b800807b90ca06947c600687c300c87b901fc7c501547c100dc7bf01d07bd03807bb01cd889025d88003542360024d49044c239013d2fe018de0a0081f1c0524d4a01945930001307005df2507848e1005669100647c900a023d00611ec000c0004348c2f2388356047c02300687c300c87b901fc7c501547c100dc7bf01d07bd03807bb01cd889025d88003547c706942360024d49044c239013d2fe018d307005de0a0081f1c008df250134d4a01948e3007d0cb09bd9a301847c900a023d00611ec000c0009a410d2238435600540150d5c03f432c04473a40f4047800204740b873c40a4434c03347a800f048400e9a4401947b000300027aa4790c2f048800f00242370198239013d2fe018d307005de0301d5e0a0081f1c008df250134d4a01948e3007d9a301848e000551ec000c23d00600009a411e443490ca0d5801500242370198239013d2fe018de0301d5e0a0081f1c0524d4a01948e3005599a0101307005df25078423d00611ec000c0009a411e443490ca238035600541a5352411308e404f1f181ad4bf003a78280207c680bc352806566640c9238c01f4bf827b668c0450d480040d440404c1c0177c941e11f2402808f401847b0003000269066691e443490ca2380356010001a1ee40c31f0c1071ef40af1f1c0a01f140421f040241efc0571eec0566228174621c11b622006908d800908e414778201124c2010b4c180ca4c140b13528065239000a2384061237c01e236c01d236401b238c10a235c0162354025234c013237400c66901ba6688022668406b667407a666c035666406a1f2402808f4018000269047ad0d20d5c03f037c005062400904590cb0111ce903d011e000811d0461cef04350d101f90dc017c7c600687b9030c7c3041c7bd02bc7c501087c100907bf015c7bb015989202a988a05d1887046d88801a42360024239051de080449308042d310068930502c530607c0d4a01948e400288df00788db00748d9006c8e304288d700588d500948d3004c8dd00308e100f19ac071d9a406e99a200899a101ad99d01e999b00d599901a835600b45930000b15001e69100647c900a023d006000047ad1e4434cc2f048812000cc02d000269047910d30d5802d0411e0301d5307005d2fe018d2fc00e8d4a0195f2501b1f1c035df1a02608e30054350001199a031c35301150ca04b59a2010c8e000cc23d00600009a411e4434c35600b40c7666c015432812d23881000d5c03c238002d43480a473c00b29a440191ab400f08f401800027aa47a91e430bc122003c0df0014189437012f434419e432c0c7002412066b01c7668406b666c035164c0002c540070002690434c8e10d5c03c00687bf03107bb02b87c504ac7c104a87bd00b07c701f47c302247b9012588f03e988303e189205d988103dc238002423703ed30d039530102c12ff01653100645e1502d08e40029f2e0490d4a01948e307b11f7046577901c86a202e469f01706ab00ac6a700a9767050176e02a011c000811f03d1ce801110ca00f08df00788db00748d9006c8d700588d500948d3004c8dd00319ac071d9a907319a200899a101ad99d01e999b00d599901a835600cc6af001a69100646a900b412100390d20291cf002c86ad003c7c900a023d00611ec000c0009ea91ea4790c2f238012200b401a1efc0c41f1c07e1eec0ae1f1412b1f0412a1ef402c1f0c0891ee4049623c0fa621c217620c0f8624817662040f708e000908dc0fb4c340e54c140b14c040b04c4019178540b4239000a4bfc1ef7cb81243528065238c1a147dc11947bc1445de41945dc41231a7800d1a8c0881aac02b1a9c02a1a940361a840315db416b5db80a80470002047c0d473b810e434018900100df437003c00241161abc006164c0002c540071aa402d048400e66901ba66a41cc237400c666406a234c013666c0352354025667407a235c016668406b236401b236c01d237c01e66880220d5803343480a473c00b21ab400f9a440191f2402808f401847b000300027aa47a91e44328c2f238012200f001a1f0c3271f1c05f1ef402c1ee40c31f140421f040241efc057,
0x1434c023048800f9a440191abc00608f401847b000300027aa30bc00f0071304016d2fe018d2fc00e9f220265f1c035df1a026035000103530115307005d9a2007df2507848e201188e100551ec000c0009a41e0b43490ca0d5801c00dd88001387c00069e0301687bf01287bb01007c500ccd48014cd470338d4103acd3d03a9e000a3587f00c0d4300bc7c300c988900ec23800247c707a8237009cd4b0080d450098d3f00f4d3b00d1e0b00707bd07407b90715304016d2fe018d2fc00e9f220265f1c035df1a0260350001035301159a2007c8e20119307005df2507850cb01108e10055ce9044435700fd1e405051ea05b976709c976d037a691006469f01506a3027c6a9017576f050d0d3008c6af0018122003c7c900a023d00611ec000c0009ea8c2f1ab002f06947c600687c501547c100dc7bf01d07bb01cc7c300c87bd04207b901fd8800355889025c2360024239013cd49044d2fe018de0a0081f1c0524d4a0195307005df2507848e100547c900a023d00611ec000c0009a410d243288e20d580460010351066c353011599d09999a2007d1ec000c00047988e30d5803800346ab0ba86a70ba46a50ba06a10b9cc2d03a4c2904d0c2704ccc2304c86ad091dcf000e069f01506a3027c6a9017576f050d1ec000c000434cc2f1ab8123008c01a1f140551f040371efc0741eec0731f0c032620004e622403b08e000908dc066780c04c352403e351402634fc03d782c1ad34ec1b41ef41d01ee41c54bf80634c1c0174bf003a7c700d77c940437c680500d400040d5c0350d4c0456668060668801f23880651f1c1ea352c0464348023479000f048400e9a440191f2402808f401847b000300027aa30bc122003c053351c0a5350c092350408234f40810001e033528d483510d3e34e804c0024237025c239013d307005df25010c357013188803847c60119e0a008269100650d2008c23d00611ec000c0004794d4b30bc12204800460449e09046d1ea035188601f9cee043811e00090d0062411d01e0004037dce9013000904590dc017d0cb01f589202a988102e8236002423902a5310068930502c52ff01648e400288df00788db00748d9006c8d700588d500948e301808d3004c8dd00308e100f19ac071d9a200899a101ad99d01e999b00d599901a85930000b15001de0200e47c6011a69100650d2008c23d00600004794d4b30bc357048812001300891f080511ee40491ef41e762040ba62502c208d800908e40a94c4826a4bfc059239000a235c016238c060234c013237400c237c18e236c18d236411f235411e238403c66b81d1668406b666c035666406a1f040240d5804339840ef39740ee396c0b6395c0b562200467c900174c1805e7828020780803908f401847b0003000269047950d3352c7c601180500d5c04d7c6c03a39940944bf41ad7c9418047b00031f2402808f40180001e0b4c190d31f1805e00288e501648e301808d3004c8dd00308d7053c8df06388db06348d9047c8d504788e100f199b00d599901a8356010ce5906d5f1c05f52fe02a42380024e6103bce5d03b8e5b02d8e5702d423701a5f24005c23d00600009a41e03622130747950d30118043668c06c23801e10d400040d4c04647b00030001f25434c356010c00a2394059238c060237400c234c18c235c14f237c18e236c18d236411f235411e238403c666c035666406a39641b57c7017d00026904bfd1e5434ce603970e5a3958e540d5c058015c7be00687c501087bb01587c900a000062247c61f087c01ef07b80144045668801f0d4800423881e40d4409847b00030001f1a434c35601400dc23881f00001306434ce640d5c04d00687bd00b07c302247b901247c702807c501087c100907bf015c7bb015989202a988102e988801a4236002423902a530603292ff01653100645e0200e48e40029f2e0490d4a01948e101848df00788db00748d9006c8d700588d500948e301808d3004c8dd00319a200899a101ad99d01e999b00d599901a8356008c11e000811d02e1cf1029269100647c900a023d00611ec000c00047950d230bc12204800230441654004000807b90ca0169e080259e020139887049d88100dc7c000687bf01287bb01007c500ccd48014cd4103acd470338d3d03a9e000a3587f00c0d4300bc7c300c988900ec2380024237009c7c707a8d4b0080d450098d3f00f4d3b00d1e0b00707bd07407b90715304016d2fe018d2fc00e9f220265f1c035df1a0260350001035301159a2007c8e2008d307005df2507848e1005669100647c900a023d00611ec000c0004348c2f0d5811f008c110595001000201ee432805a7820096780804e621c31d6204074000269078053054bfd0d235247bf08e404a0441654004000807b90ca0169e080259e0201398870c7188101cc0009a41e014c152ff4348d491eec2390100110595001000201ee432805a7820096780804e621c15e6204055000269078053054bfd0d2,
0x100891f700651e70ab11e303c811c000811f0351cee008c1210038c31002cc2f003d0d2004176601717690904c210604123005423d00600009ea9cf15d911ea1a8869f006400908dc14608e404f78041377828020352822d4c1c01739941144bf003a238c0387c940437c68050434801008f401847b000300027aa47991e20d580250080d4a08b5e0b0179307005ce6504507c701488e300e1f25010df1a014269000b435700891e501e1ce9023d0d200411e70ab176909051ec000c0009ea91f64788c251a7c11d008801a1efc0c41eec0ae1f0c048623c0fa620c0f861fc1714c340e54c040b04bf4109239000a23840411f1c0529a400271f1412b1f0412a1ef402c1ee40e2624817608e000908dc0fb78540b4352822d39942984c401917cb8124238c1a1237c01e236c01d236401b235c0162354025234c013237400c66a41cc66901ba6688022668406b667407a666c035666406a47bc1445dc41231f2402808f401800027aa47d8c251a7c3570474022037c0050e110cd07890cb01f50dc017dbd00d247c60068b08011c7bf03107bb02b87c30120b0705f988f03e988303e188103dd87f05c400906ed30d039530102c12ff01652fd0424b130bc0b0f0bb8b0d0bb4b0b0bb0b110bbd654056c8e4002858400148e100f0589054c591055c58d055458f055858b05505870548b15001c59300006ad09e4c2f003d0d200419a907308dd003199901a88d3004d99b00d48d5009599d01e88d700599a101ac8d9006c8db00748df00799a200888e306851ef0511771048d9a406e87b903887bd00b07c104a87c504ac7c900a00009eaa690624cc251a7c35708e411d009c0a330ac1ab309416430c400b30bc00f00027aa73c5cee308002300346ab08a06a50fa06a10f906a700a4c20028cc2b06acc250590c2d03a5cef0351cf005bc11e000811d02a069f015012100386af0018c31002c6ad09e4c2f003c12300551ec000c0009ea976e47a86a81a8802103786a901746a3027d76c05b976f050c6af00186ad09e4c2f003d1ec000c0009ea91ea048c01503786a901746a3027d76c05b976f050c12200551eb00fc356004269101b400701dc6af00186ad09e4c2f003d1ec000c0009ea90d20040008000c16a001413d0024208597c18f5930014592c1591610005162415316441571634155163c156162c154161c1521a780b91aa401c437002e47dc0191aac02b1a9c02a1a8c07b5db80a80470002047c09e30b40e930a4134309c133308c13273c00b2048400e1abc00630c400b164c00047ac03f4794039780c0a9432c07d62040f74bfc059432415d61fc1714bf410908e000908dc0694c180ca62240a01f181cf1ab427930bc00f398c211239000a234c013666c035235c016668406b2354025667407a237c01e236c01d236401b237400c666406a238406166880220d580103524113782802035280659a4406d001c077238c01547b000308f401800027aa434812200540a330ac09c309418230840d930c400b30bc00f00027aa73c46a9048801c02706a802e4c2a028c69f0650c2507e0c2107d97780465cfa05146af0018c31002c6ad09e4c2f003c6a700a86ab00ad76e02a11ec000c0009ea9cf147dc6a2048811d00640ac47d81ec47b81a1048c2eb479406030bc00f666c03566901ba66b01c747ac03f9a4406d001c0770d5801000027aa43488e30054110595001000201ee432805a7820096780804e621c12762040371f0001a1efc04a1eec0401f14033780028d61fc0301f0c032622403b08e000908dc0271ef41d01ee41c54c1005b4bf80634bf003a7c880997c700d77c680980d400040d4c04535201cf668801f398c11d23880651f1c1ea352c020351402634fc03d34ec034782c0194c1c0177c941e123840151ab427930bc00f9a4406d001c0771f2402808f401847b000300027aa4348356004005b7c880994c141c20d40004621c15f0d4c0451f181cf668801f398c11d2388019434409559480701f0c0321ef41081ee407f162018862240971614014595001008d80095934021163c26e00201ee08e404f432801c35241131ab427930bc00f164c0004c1c0177c941e123840159a4406d001c07747b000308f401800027aa782d0d20d5801900288df03908db03208dd012d9a002699a3011435200103510265f23016d3050709887057c7c600687c501547c100dc7bf01d07bb01cd88003552fe018c8d30829f1c05248e505608d503148d7038c8d903187c900a000043408e223807c21ef07b80d5823700640891f080511f1c0a01ef41e71ee40c31f041e962040ba622006962502c2622817462703b108d80094c4826a4c2010b4c683444c180ca08e40a9239000a4bfc1ef2384061237c01e236c01d236401b235c0162354025234c013237400c238c2eb66d81dc66b81d166901ba6688022668406b667407a666c035666406a0d5801c780803947901415d9c1937828020432c1ee352818700241391ab002f,
0x166c41d847d80b478500fb47b816778302bd4c2010b66901ba437005f434407e001c011164c0009a440521f180511ef402c1f0402462200691ee40e262480aa4c401911f0c107621c11b08d800908e414778201124c140b12390175396411539740ee396c0b6395c0b539840ef7c900174c180274348010395413b7cb8124238c10a47a8014668406b0d58004238401908f401800027aa4790d4b0488002001458708d4585056d6520e2565506ec000434d0d01648590163858c1628588002401f00145870c085890758585056d65c0e3d65506ec00800710db0c918910eb9e120dad1f40e8dcf80d78c260048c2d07ecc2907e80030531cfa05c0591107058d106058b105858f1068c250894c230f9d77901c8c31002c6ad09e530f0cf19ab07390dc017d0d101f8593000269101487c601447bd00b07c1009188801a47b9038989202a87c3041d887046c11e0008121003811d02891ee059de0c0af5308042d9a406e91f602d1e1403ed31006442360024239051de08044930502c48e405d4e590454e5d03b8e5b02d8e5702d4e6103bdf24005d306009d0d20040e5504edf2e04908e304291ea00519a101ac35600108e10064c2f003c23d00600009ea90e0352cc2a30806a3048801c011cb130330b0f0398b090f7dbd6083058600156550620b070d345850c04b0d02ccb1109d4b0b09d058901c1bdf0e3965d0e35be50e4dbd50a916530a8c004002000700445930000b15001c0009a410e043690d34340590163858c1628008000801c00f269101050d2004035600100009ea88e1006401a1f140551f040371efc0741eec0731f0c032620004e622403b08e000908dc0664bf80637c700d70d400040d4c045668801f780c04c238822d1f1c1ea352403e352c020351402634fc03d34ec034782c0231ef41d01ee41c539940944c1c0174bf003a7c940437c6805043480101f2402808f401847b000300027aa0d58004073e69101b48e104b40070e050cb029931b01d931303c130b0619314064930c0641304016df3903fdf3105edf290711f320749f2a0729f220264350001035301159b604319ae068d9a60ce19a2007c7c10bc48e208b47c707a8d4900f8d4b0081e0b008ce630a54e650251307005d2fc00e9f25010df1a0140357005520007011f80acd1f00e8011e000811d02e1cf1007012301917820c5d77a0c517720c4576c048812100386ad09e4c2f003d0d200411ea005023d00611ec000c7c900a00009ea86a9005411b621807e4c140b14340189239017500100df0024116238403c2c54007164c000432c07d437005f9a440521f1801a1f0c0891ef402c1ee40e21f140421f040241efc0571eec05662040ba62480aa622006908d800908e40a978080397820112352822d4c40191396411539941b6395437a39840ef39740ee396c0b6395c0b57cb81247c740637c90017238c19c4bfc0224c18027668406b666406a434801047900b75d98087478820f5d901210478002048400e04740b873c401c048c06447a80145db01221f2402808f401847b000300027aa1aa4357005400204740b8047c16c73c401c5db01221aa0014048c015048400e47b000300027aa47a801402e46ab08a176e00846a700a4c200048c2d0200c290244c270240c2302386a30220c2b06acc250591ce806f576d05b1cef035011e000811d03cd76709c869f00511e4006412100386af0018c31002c6ad09e4c2f003c123005435600940009ea91ea1aa0014006469e003576503746ab00ac6a700a86a500d86a100c46a301ed76e02a011c000811f0278c2d03a4c2904d0c2704ccc2304c9cf002c812100386af0018c31002c6ad09e4c2f003c12300551ec000c0009ea91ea47906a80064094399004d7c9418047b00030001306434c357009c0040d440fc0d4c04566840a1668801f238822d352c020782c02539940944c1c0177c94043434801047b000300027aa47a835600940230001e0b4c190d3009409708d800962200e108e404f1f1805e08f40180001e0b4c190d3008c22d352c03939941b6780c0147c740634bfc0224c401914c181f07cb8124238c060666c035434801000027aa479469f0d5c014005164d04f45840014004037c0090458589054c591055c58d055458f055858b0550587054859300010cb01f50dc017e69101487c600687c302247bd00b07b903887c501087c100907bf015c7bb015988102e989202a988801a4236002423902a46ad09e4c2f003d0d200407c900a023d00600009ea9e034c453074bf869f0050197398c17c23940599a40058395413b3964115397429639842977cb8124395c0b5396c0b67c900174c181f0238c060666c03500012ff47950d30d5c022065ce6305f08e5016669001612fe02a4238002423703ede1502d1e0200e4e5b02d8e5702d4d4a08b5f24005ce650a613100644e610a5ce5d0a58e590454e5504ed30607c1f2e04908e3018199b00d435600951e40501ce80188c2a028cc25,
0x100687bf00187c700147b9000c7c900a07c300047bb00107bd00087c1001c7c500000000000055620000000007c50000037620000000007c1001c074620000000007bf0018073620000000007bb0010032622400100007c3000404e4bf8000780c00708e00040001880000003b4c1c00108e00040001889000400908f401808dc00400002380010066780c0074bf8000000023700101d04c1c00108f40184bf000200007bd00081c54c1c00108f40184bf000200007b9000c0637c7000000012fe000003a7c6800400012fc0008149238c00023840020d5c0030001f1c000005043480040d5c0030001f1a00101f04348004238c0004c1c0010000357000c05334fc36d351c0d1350c0ec35040d034f40cf78500fb78281c308d800908e40014c401917cb81240d580437c9001734ec008351400b352c003352400608f4018238c0004348004000130700040241f0001a62202181f1420e782c0d13518053350c22335043681efc0c434f42861eec0ae1ee40491f0c1071ef40af34fc1fe78442bf623c0fa7814216620c0f862040f7621c21778241474bfc0224c040b0667407a4c140b14c340e566a41cc239000a237400c666406a237c01e236c01d235419f234c013666c035236401b6688136235c016668406b0d580437c900171f240281f1c00508f401834ec008351400b352c00335240064348004238c00023840024790001000130708e40010a15e03001c000351400b0599e03001c00034ec008001d2ff0088356010df24005d306008de0a00211e400050d20010000780c0070024237001c23902a423d0060000780d2fe001c0511ef402c1f0c08962480aa62040ba1ee431b1f04024621800762200694bfc0224c401917cb81240d580437c900174c1802378280081f1c0054348004238c00047900010001e0308dc0070130d450098d3b00d0d3f07f4d490018d4b000c0007829e03002004962040ba1ee001a4bfc0221f140421f040241efc0571eec0560d5804362200697c900171ef40af1f0c1071f240281f1c005479000143480040001e03621930708dc00701dc0060010000434800401066900008000238400202fa69000080003524006014a69000080001f1c00501b6690000800000180040e6812000040004790001026e7aa0000000238c00004067aa0000000352c00302167aa00000009a4000200067aa0000000048000108b4e650628d4b00008e405d48e10064e590454e5504ece6103bce5d03b8e5b02d8e5702d5f2e0491f24005c8e30429306009d9a101ac35600111ea00510d200400009ea8000037c009045800506250cb01f588102e9e0200e51e40008b15001c59300010d101f90dc017e69101487c601447c100907c3041c7bd00b07b90389887046d89202a988801a42360024239051de08044931006452ff016599b00d530502c48e405d4e590454e5d03b8e5b02d8e5702d4e6103bdf24005d306009d0d20040e5504edf2e04908e304291ea00519a101ac35600108e1006423d00600009ea8d4b00002721a7c0545d981415dbc14304880021abc0061ab427930bc00f1aa401547b000300027aa4790d4b00080051614234161c1d55944385593c3830010008002401f433c31a43341e262142bb620c2ba781828778101b0000c14c47a02ad47981be164441b163c4191634417162c41516244145da81db5da015c1a8000d1aac2d71a943e91a9c029309001230b416530a41aa309c1f5308c1f473b816d5db40de1a8c01c43841e830ac062308408d1a7c05c625c2c673a40f45d9c0b77860288047800247e807104740a2048400e1abc00630c400b1ab427930bc00f1aa40154c040b0667407a4c0c19d667c1b94c541a6]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 14 c_P (by decide +kernel)

def R0 : ℕ → Bool := fun _ => true
def R1 : ℕ → Bool := fun r => R0 r && !r.testBit 4
def R2 : ℕ → Bool := fun r => R1 r && r.testBit 5
def R3 : ℕ → Bool := fun r => R2 r && !r.testBit 6

set_option maxRecDepth 100000 in
theorem rows_ok : ∀ r ∈ rows, R3 r = true := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706260632414199004730082301926773535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    8 ≤ t := by
  rintro t ⟨C0, hC0, hs0, hev0⟩
  have e0 : ∀ r, R0 r = true → C0.eval (xr 7 r) = rowFun 7 fn r :=
    fun r _ => hev0 (fun i => r.testBit i)
  have hs : C0.gates.length ≤ t := hs0
  obtain ⟨C1, hC1, hs1, e1⟩ := elim_step0 7 4 (by decide) (rowFun 7 fn) R0 17 1 0 5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C0 hC0 e0
  obtain ⟨C2, hC2, hs2, e2⟩ := elim_step 7 5 (by decide) (rowFun 7 fn) R1 97 65 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C1 hC1 e1
  obtain ⟨C3, hC3, hs3, e3⟩ := elim_step0 7 6 (by decide) (rowFun 7 fn) R2 97 33 32 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C2 hC2 e2
  by_contra hlt
  exact unsat (sat_of_rows 7 4 (rowFun 7 fn) rows (by decide) C3 hC3 (by omega)
    (fun r hr => e3 r (rows_ok r hr)))

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [13]] 14

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 8 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_94037__k8

theorem PEqualNP.Outside.V_meta_94037__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706260632414199004730082301926773535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706260632414199004730082301926773535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94037__k8.upper, PEqualNP.Outside.V_meta_94037__k8.lower⟩
