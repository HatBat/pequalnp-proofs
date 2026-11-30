import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94004__k8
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

def fn (x : Fin 7 → Bool) : Bool := (1334441922242516066370932656272900437 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,2,4,6,8,10,12,14,32,34,36,38,40,42,44,46]

def F : List (List ℕ) := enc2 7 4 (rowFun 7 fn) rows

def c_Kw_0 : List Nat := [
0x156a00000000000001d080000039cc31f71a6438a190d284504a01b6000615d00d23082dcc19823022d8000000000000000000000000000000000000000000000000000000000000000001cf800000000000000000000039e000e7400000000000001b57380015a000000e6c000000007d9cd399300e60da00072e0000013f000000bf800000e580000000000000000000000000000000000024f21842cbf10a72a5f4731b30006c8be10921041cfa9b1360938000a749a7d1599f314c000002b2000e50000000000000000000000000106000000000000004f8000000004f558b93000e48000003e4e44000e5720295260a44967c5250a3000100d785335c7c0d68e40000000000000000000000000000000000000000000000000000000000000000000000000000071e00000000000e3958000000e3400000000000000003de001c6000000e2d24800000000000000000000000000000000000000920bda470000009e38a0005e85a9ac7124edc42af000919c3aae356000003860005e4bc2ad35400000385000e100000000091400000000911c1aac7047b9c0800000aad552a9550a9cf6b8000000024024486234689a91446a0508a013e69c000000000000000000000000000000000000000000000000000000000000000000000000000000024200000120800000dfc0037e0000000037d000001be37b000000000000000000000000000000069000a984f0004805dc00176000000001750000002e0213d88fd528000d0000000000000000009d0008f8ba2a43d67a8001e9000000001e8000000000000000000000000000000000000000000000a4074f38e35460000000000019c00000000000238163cc4151e9732745c83337a0ca5c40005b0006981a2a22e0794001e4272000001e3000de400000000000d2b78000ddc00000000dd80008c0007885a2a13c2dd4003740005bc003730001f00023c138a808216e0005b4000002065b00016b6e4a7c14b711163411d8cf4748e51c0ce000000668b32701449b85026c4d49a04f0000000000000000000000000001b8000000001b780000000000000000db800000000db4000006d80000000046e0000000000000000000000000000006d6da8000000000000009b46cda43db680001e8003670000003ca9e0c8d99b2b6408c0000029d0004cc001a46c6000660000000000000000000000000000001b1000000000000000000003c1a309c6894e1a10000002296a000000812350664c8221315360e5b09300002c800063534d81afb5e064d75ae35b000d68000006b2d600035700000000000000404000cb6ac00000000000328000000004000009a532a600029700000045355000d514b08925e6807f99f1c438470169000d4cf003825c0dc7f0fd1f80fc000000000000000000000000000000000000000000000000000000000000000000000003be00000000000001a9000000001a880000000000295000a50ef2935244b400350000000cf34f000d384ca34000a44001dd000000b4000000001a680000000000000000000000000000000000025859cb3165520d30440fb000000b219d1f4670cd86269658c000df694d2519b4809a8c9189dc000000000000000000034751e000001db0000000000068c2c5a280000076800344686d09a0b40130cfc0023051ccf99eb3c676ce917b390003245809710e2183086e000000000000000019c00000000000000000000000000000019b80000000000000000000000000000000000000000117336000668000000000019a8001f28b516334666000ecb32662000000000000000000000000000000000cc07c32f4568a83b99965ccb44b28d452215141625180019632b1bc7619532900000194227000c9c001d764c00192b240006619180064400190b20000a2cb096063ea28af92b32e5787b99615e1300881205a0400a00c04001000802,
0x1000000000000000000000082a00000000000000000000000020a000000000000000000000000000104c0000000000000000000000004128220000000082103e0740d81902e0540900004c0000003e20d39800000000000000008600000000000000000000000e5800000000002720000013880000000204407001018000000ec002028000005440000012a0000000024685c0009400000021875394000000f50000006e0000000006d9910000000000042c00000000000000620000001081e922000000000748080001783c1e8000000930000002f8000000004112180600000215000000002f04282b0000003920000000018648061000000304000000002486d0f300000025800000000790368041640011f0561b13826f23c0020080000100000000000000002ef00000000000000000002130000000026e000000003ff000ff800000000ff4003fc000474000001e29b4489c85dc3c00002700071c55a6c0008486005800000000150320fedfd3f9000fe000000000000000000000000c8001de1cd76bf729e3b80001e7ec470392117ea9ac55023000000480810e2718c7a107e8000002ec7e6000003f27e20ec00000000364a72eb4d4fc01a8000009a47694d38a9a1339c438600054a6631c9942b841384129f7bee298634002ea41e000000000000000000000000000000000000000000000000026400000000000000fb400000000fb0003eb0000000000000046df50007d263174800000ba0000700007048d000000fa10714b000001f38bf5cef9800000000000000000000000000000000016000100529733e54c6464000567c8460a4a0d7c68308b85e5ca000e006b290f89722627c200000000000f81ef8000004580000000023cdfbde000f745f0000009848aa0b5c6001712e10340001d1477b8000a301b17a3607618b37c2f17006f37a001ed800000000000000000000000000000000000000000003da000000000000000000000000000000000000000003d9000828000007b0f5d6fbd6000f556f114000b75ea2dc000b6d6d3d3000001e92605b2000002d800000000000000000000000008243f800226000000003788216b84940e3ade8a5f0004488898a312f412f1bb5ac000002d500000000110000f3c003ce000b516980079a97569000000f312e25b000621e5ad1000f29680001760b9030000000012d06a00003567a590006e8002ce4b0b3502a574acb30000d70000000000000000000000000000000000001f800000000000000000000000000000000000000372000000000000000000079200000000000088000000000000000000000000000000000002cb04c0012a800000f21e3bc6000f14003c4000020002ca000f0c0000078400000000000000003c104a001e000000000000000000000000000003a80000000000000000000000000000000000000a000950003bf00000000000000ef800000000014002c9000000000000000010200077a000002c8012001638000000000000000000000000000000c38000000000000000000000000000000002c6054001de0000000000000000000000000000b140c0005880000000000000000000000000000ba00eb0c472c2582b0101abf37080900abe0003a42e90f57aaf1002bb3fe7f8febbb000000003ba0000000000000000000000000ee400000000ee0003b7000000003b600094c000000000000000000000000000000001da8000000000000000000000000000514fe2ba4a4ae5da2b8766ec9d8800000358742b70000000000000000000000000511d8000000001d7800000000000000000000000000000000000000000000000003542a9b775c00000000000000000000001f45ca5175aeb0003ab754000003a90001505c0003f67e9d41f974ee99d2800000e91d180056c00000000000000000000003512800000000000000000e88000000002a0fc000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045b00000000000000000000000000000045a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022cc588aea198d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004568aa000eb31a0000000000000000000000000000000008a800000000000000004530000000000000000000000000000000000000000000000000000000000000000008a514542b1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a08958c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022462e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c58000000000000000000000000000000000000000000018a80000000000000000c500000000000000313000000000006240000000062200000310000000189d589e2b86e9d40011381f44d61e88d87222442a11868008984a9419d3504748e89d05020000030c000a000044b0008800000000000000000000c2c0e21f32a0000000000000000000000000000000da180569292ba4a0ae15b2b449d853090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073ce727f4fc9f53e27b4f49e58444a60f12583305608c0c0000000000000000604002240000000018080000000000300000000002ff0000017f0005fb11c00000000000000000000000044619111463c448871086300000000220c4087e0021f00087b0f21d8000010ea1cc38000498929242b2bf17dafa43cbe57c000000000000000000000043786d0d61a4338650c57baf6860bd53c2f42b055cab1552a8650e6a1d3268710da774ed0bc62af34ea54c182f20b4868e62191089d07b42e3240a216c2c8560000042a8530a2138000010980700300c0000042501603c0b8002a405612423000000000000000000042200000000000000002108000000000000000000210000000000000000000000041f000000000000000000041e000000000000000000000083a000000000000000041c000000000000000000000000106c00000000000000008340000000000000178c1983105c0000000105800000,
0x1512c794428763ac7113000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000117c00000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
0x101dd1b604051b302c51ab04011a703fc7c8003c7c30d847bf0da87bd0db47bb0dbc7c704a587f015d84f008984700e984300d18520075856006185a0fdd882009988a0ff58920bb989610007c501407c1013c7b9013823c000d89a0af8d4907d8237015812100146af0008c31003423900a9e1c0db87cb0bc423b09d00009ea9dc04c613144c413084c012fd4b612d44b412cd4b152c14af51a243950890bb801030ac17e309c0a5309413d308c1f130bc0e4739c0be72dc06a72bc08e72ac114729c14600011e246c91aa46991a24224c3030b0c28308011f0edc01030bc44530ac444309c4433094442308c44130c400d00027aa30b0c2830806ad04883b6000011f0b9811d0459764059d73903e400047891b71aa412204802e6000011d083411f051d76902617340130000479d1b21a9412204803b5000011d045811f06f9739018572c02c000046dd1aa1a8c12204803ab000011d046011f082973d021d728025c00046ed1a61a8412204803aa004c6a9059c6a501306a302c06a1025c6ad08bc6ab00dc6a700d869f00f97650b99735051d72d06f972908297250f6d7800fb411e000011d0ba400074091ff47891b246a91a646890891ab812204803a803307c8003d1ff03a07c704a47c307487bf07447bd07407bb073cd4a012c23c000cd470edcd430ed8d3b0ed423901ac7c501407c1013c7b90139e140db989a0af82370159dc11060d490438d4507fcd4107f8d3f07f4d3d07f07cb0bc4d4d0bc823b09d000078713184c412d04af51a2439436e0db91f70ee07c8003cd4a012c7c704a58920bb87c307487bf07447bd07407bb073cd470eacd430ea8d3b0ea023c000ddd40afc23901ac7c501407c1013c7b9013989a0af9dc11060d3d07f0d3f07f4d4107f8d4507fcd4904387cb0bc4d4d0bc823b09d00007871e144c613104b412bd46890e508d836e012cd4b0614d470434d430430d3b06d4d4d0bc800077051a23520d443500d3e34f041801f0d4a112d1b604047c8003c7c704a585200747c307487bf07447bd07407bb073c23c000c23901ac7c501407c1013c7b901387cb0bc423b09d0000775189b4c612d03520d443500d3e34f02360afc00f1f242951f1419f1f0419e1ee416860f80a808e00031f1c0b208f40581f0c1361efc1351ef41341eec1331f2c2f108ec2740001dc062693184af51a243942360af80ae399c06c399405f398c0ac39542bd395c2003964201396c1b739742be397c20239842bf39a4409a77c3e30001edb23943560af4006399844d4af416a239002c238c418238437023742222364221235c220235428365640f2395c2003964201396c1b7397c202234c1a6236c1a7237c1a8239c4084f5840a0001edb66d43570dc008d399003d468c29e65640f24f5840a0001edb238c35710602c0398844c422437065640f24f5840a0001edb23843570dc0428a3141910000d4d0bc8427a31419100007cb0bc4426a314191000023b09d00ae397c202396c1b73964201395c2007b6827439842cd39742cc39542cb7cd8419398c2f139941529a40027399c2f29ea819139a440900028c5064402c23741392364138235c16e235410265b007365a409265840ab65740c1237c1a8236c1a7234c1a60d5801f66d04180d440f12394274238c02f23840599a400279ea81910d4c01e7cd8419239c4084fac2f04f9840e4f7840c4f6840b0d544034f5840a50cc3f500028c57b682741064000a315f36106441966d04180d440f17b6c41a4f5840a00028c57cd841902b8e610afce5d0af8e550af4e670bc8e650548e630bc6690009e7aa0644e570954e590958e5b0810e5f095ce691024000a315f367b6c41a00b08dd08888d908848d708808d50a0c356007c35302088df06a08db069c8d306988e509d08e300bc8e10166690009e7aa0644e570954e590958e5b0810e5f095c8e71020355100d4330fd4000a315f3666d4350106402c237c0cf236c0ce234c0cd656004a0d4801f0d5c01223740a123640a0235c09f235409e2394274238c02f23840599a400279ea8191239c4084f5840a0d5440350cc3f500028c57b699b40d40418108a1220fd400050cc3f510861220fd400050bc41710821220fd400050ac416107e1220fd40005098415107a1220fd4000508c41410761220fd4000507841310721220fd4000506c412106e1220fd40005058411106a1220fd40004fcc41010661220fd40004fbc40f0bc21220fd40004fac2f010561220fd40004f9840e10521220fd40004f8840d104e1220fd40004f7840c104a1220fd40004f6840b10421220fd40004f5840a10b29df0f8c00039a440910ae9df0f8c000239c40810aa9df0f8c0000d54403108e9df0f8c00084883f5105a11c102109c081a11f105c00600511b60f8e1211062690009c12010912d00fd61230bc27aa064423a10953ea100e8c410b435410a610f1026111102a113102e11510321171036119103a11b103e1251044000a77c3e3,
0x1025c6a0004c6a90dbc6a30da86a50c9c6ab00dc6a700d869f00f9780083811c000011f0edc6ad0ed8c2d0344c2902d8c2102d5d020ea012302b51fe03311f30db11e304c91b302c51ab04011a703fd09d04107c8003c7c3032c7bd032596d0b6c7bb02247bf00c47c704a588f084987f015d84f008984700e984300d023c000c23901ac7c501407c1013c7b9013989a0af8d4907d82370159dc10d852c0005dede02452c400a5ee203092cc0021eea02052fc0091f1a036930c06e1f2a101d088022995800d508c040d95c03650900781960047d0940691964084d09805bd96804810c807a9998064012100146af0008c3100367ab009e69101647cb0bc423b09d141610453e610393e210353de10313da102d3d6102942610540004c612bd46890e5399ce6423888e10d442db04f9ce70f94c2e0c29764059c0009ea91e24324c2c30a0c201aa4122047436f0415caf0f74c2e097972c02c00009a411aa439509c425509142350891ab06a3047436a0e79cf70fb0c2a0da8c25049177407780009ea91f246c909930b0c2830806a5048811d0c9c25e164445616344500002690439509c425508d4224c2e1ab06a3097801030ac43d309c43c309443b308c43a30c400d00027aa30b8c2c30a0c201aa41220c280112c2c1ed2c341a92c4417a2c2413b2c4c03f2c3c0526e401876e6010f6e901126fa018a00100012c1c0c40024048588c198587c161585c1d6583c15f428030a161000b001c016164c00e2c5400a161c0601624085162c086163c0af000c1bc599c25e0002690439509c425508d4224590163025e043db9905e00040004b12004400301a4b110bd8b0f0bd4b0d10bcb0b0bd0b0909dcb070bcd6170c9d60b057858e002c58b09785890e045870dbc00902f0591032058d025858501b400700585930038b1500280009a41667439509c425508d422425e0004005097800301a561e08a160b06580004271089162c008001825e0044b13090cb110e08b0f0aacb0d0e05b90061c004000400301a4b0b086cb090868b0709d960f0a2960b05740070058b1500280009a4108d422458900203810004005097800301a561e089d60b03d80004271089161c008001836f0004005097800301a561e089d60b03d8586002c00902f058501b56660c290a103899710485ef200252d4006185701dc5910a1458f075458d0a1058b0890589088d1bb0ea9088022995800d508c040d95c03650940691964084c00700585930038b15002812100167ab009e69101651a703fd84300d12c0005dede024412302b53ef103d3da102d3e210353d61028000439509c399cc2e23847c91ab06a10d4423d0db40112c241ec2c2c1ed2c441772c341a96e302056e401876e6010f0010001002430a585c1d6583c15f582c1952c4c03f2c3c0522c1c0e3161000b6fa036d000c1bc161c060000166643950a0425508d4224b141648590163858c1628588001830a0044b090e2cb0d06a4b1102d0b0b04e9bd10f4db98043dba003a800400040090c2961f05856170758584002c00306f058701816670b6cb1300fcb0f0148b07038dbe80dbd0cd08f999d0725f1e001d300009988301e10a103891e70f9d9710485ceb06cdef20024c2600405910a1458f075458d0a1058b0890589088d2d40060c2f04f185701ddcab0b891bb0ea8c230875728025c6a0004c6a50da8c2b041cc2506c06ab06706a7066c69f0589cba082d738045811c000011f0edc6ad0ed8c2d0344c2902d8c2102d46a90b986a30eadd020ea012302b51fe03311e304c91b604051b302c51ab04011a703fc7c8003c7c3010c7bd00e185200752d1001109c08f1eef03cd088022995800d508c040d95c03650940691964084d09805bd968048000700585930038b15002812100146af0008c3100367ab009e69101647b901387c1013c7c5014184700e92c400a5ee2030987f015d2fc0091f1a03687bf00c584f00892cc0021eea02047bb022584300d12c0005dede024541b10493ef103c7cb0bc53eb0bc13da102d3e6103941610453de10313e210353d6102800065b589b46890e5399c8e11f1835108f42db00040050b6c00301a564e08ad60b03d8586002c00902f058501b4000599d0e543310891648590163858c162858800182db0b6d64e08ac0040004586002c00902f058501b56660db400301b80006fa10e543310a01648590163858c1628588001836f01f962306600080004584002c0050628587018000301b80006fa166643950a01648590163858c1628588001836d0298c2e0041cb70f84c270494c23048d7340130c3100340009ea91b24264c2c30a8c283090c201a94122047436a07347c80878d481060d4b0614d450508d410504d3f0500d3d04fe8c506440009ea9dc14688e64238836106706aa004c6a7066c69f0589738045811c000011f0edc6ad0ed86a90b986a50ed46a30eac6a10ea8c2d0344c2902d8c2102d5d020ea012302b51fe03311e601e11e304c91ba,
0x10554b090550b07054c58c002c58b0cf45890cf05870cec5850b6d0cc018d0a0013509c00c9882009985600618520075301001d2d500252d10010591116058f1155f1f0725ef30485eef03ccc2f061199c0081970007196c0055d0302d91e601bd1ba00ad1b60154c2809fd7690d3573d0591739066c5930038b15002a691005108d026584300d12c0005dede0245091032984700e92c400a5ee20309099018984f00892cc0021eea0204009037141b10493ef103d3eb0bc13e610393de10313da102c0004394e67238c7c71ab06a70d4423d048c0060d18001000c2d900142d5593c0f858680dd00010cd426058b00200060cf4001000c11000142d1587c0845848197000109d424058900200060cf0001000c20700142d0588c076583816000010a1423058700200060cec0112c341aa2c243802c440b42c2c13a2c4c03f2c3c0526e741ba6e443ca6e800ea6fa018a0010001000c1102c1c0c4599c06d587c1612c5400a9a4401400010e54275098423058500200060b6c0112c4c3142c3c3122c1c0c42c443132c343112c2c3102c2430f161000b164431a1634318163c319162c3171624316161c31530bc184740c0b5308021f164c00e2c5400a000269043946ac1a7c12300201d20040c2f0e3cc2d0290c2b092cc29028cc270928c2507c0c230924c210288000729d08830c01d10ed81230704c2d031cc290318c2103157800d480009ea91ff43946ad074012935240d21f1800f422436a1f0c1d21efc1d11ef41d01eec1cf1f142821f042811ee428008f000308dc35308e402a351c10d3514142350c10c350414134fc14034f413f34ec1b578700e877000e61f242e21f2c2f108ec27400013184af51ff468d0e5352c1cf0ed81230b80c2d031cc290318c21031572408bc6ac084c6a10d5023d0da8d470434d450508d430430d410504d3f0500d3d04fcd3b06d5dc00398d4a08787c90b891a20b6c12100167ab009e69101650e4034108802288e000b08d306988db069c8df06a08d508dc8d708e08d908e48dd08e995800d52c0005dede02453190031f3709c8e66006c8e710228c506454330fd53da102d3d6102800066d52bd39908e42388351084c0131a9404c1aa41dd1aac0371a9c0361a7c03e5cd405d5db411a1a8c2135e000490488000047c33946c80b747fc0e8774008f787402a613c33a47a81fb78200f008e000308dc0ef621c25e1f1c0b21f0c1361efc1351ef41341eec133626c26f047401a5c943384b201867b982ef4b300087ba80814bf00247c680da4c100257c8812204840051abc00230c400d9eac0279a4405908ec274507841350584114f9840e4f8840d0001318468d0e5399cd4b23847c81ab06a00d4423c084c00f1f1435f1f0435d1ee435a1f2c2f1000184f1f207c61f087be1ef07ba0ce800f1f143681f043671ee43661f2c2f100018871f207c61f087be1ef07ba09780047bbc0f34b4007165b010408e0003427025e08dc26930bc0e4775007c772424f729c1f046d805546ac115309044a5ce40615cb00b04b100297b880c2422008a6560035423010365700d942501a465902139a440594fac2f008ec2744f8840d4f6840b4f5840a4f7840c00010e5399cd4b23846ac1a8c35108f0123084c0131aa41671a9404c1a8c3461aac0371a9c0361a7c03e5d9414a5cd405d5cc43e05e000490488000047c33947fc0e847883af46c80b746b83a2787426f78003f9774018e77303f108d800308e406b047401a5c9433808ec274000189b4c612fd4b352c9468d0e5352cc301ab86ac1a8023c048026f0040c2f0610c2d0290c2b092cc29028cc270928c2507c0c230924c210289d03052dca600e40005c911fe468d0e530c011f0ce40131aac33d1aa433c1a9c33b1a9433a1a8c3391a7c33800017251ab86ac1a80338000011f063012302f51ff03a11a607dde1d09bddc4099c236000c23901ad89a02c87c6003c7c5067c7c303f87c106787bf03847bd03807bb037c7b905a183e0d5011d006978003ed728025d72508b823d0da87c90b88d3b06d4d3d04fcd3f0500d410504d430430d450508d470435dc0039823b09d07cb0bc40004c612c14af51a34395089352c6a10480354003c7c50a5c7c10a587b90d5184209a1dc507dd1a702f4122000011f06311ff03a07c304d87bf04d47bd04d07bb04cde1d00a989b01ac238000c7c7022023701007cb0bc423b09d000060f97815ca53184b052bd4224d4b1f2023c048011c0d5000f1f1c0881f0c1d21efc1d11ef41d01eec1cf1f142821f0428160fc1c31ee42801f2c2f100012bd4224d463510d423500d3e34f0d3a1f2023d0da800f1f1c0b21f1419f1f0c0fe1f0419e1efc0e11ef40e01eec0df1ee4168626c26f60f80401f2c2f10001e1d4c612bd43947c808dc3530738d4a012c23d070cd490734d4709f8d4509f4d4309f0d4109ecd3f09e8d3d09e4d3b09e183e0d4e8c50644d4d0bc80004af51a31f242e204f1cab0b88c2e0db5728,
0x1162c008092c00100140bb000c0695998060582c0f6001c0eb00010e44224587002024a002c587058058b037458f08b45890664591032058d025858501b560f096d61b06256530825666035c593003a691005000703ac00043910d1426508d00242490044b0907b0b0b07b4b1305e0b1105dcb0f0ab0b0d06a5b8c0815b90061db98043c004000400301a4b070311617075960f057d60b0654b15002a6910050000425508d42245850020006075801030b40a430ac24b30a40a3309c24a30941f0308c24930bc45972980390478000048c21f308430f047401a42200d21a780135c9433877000a81aac45f1a9c45d1ab42251aa445e1a9445c1a8c45b1a8445a60fc1681f242e204840051abc00230c400d00027aa4af51a34390d4a35247b908e41f00310b060044009035cb130c50b0f0c48b110c4cb0d0c44b0b0c40b090c3d66701b4584002c5910c6858d0c6058f0c6458b0c5c5890c585870c54c2f0391ca702885930038b15002a691005000703ac000439108930846ac1a7c30f003c7c3032c7bf00c47bd03247bb02247c704dc7c501407c1013c7b9013987f015d84f008984700e984300d189a01607cb0bc40004c612fd4b352c54b050e41f2023d0e1c00f1f0c0cb1efc0311ef40c91eec0891f1c0881f140501f0404f1ee404e61fc057613c022611c03a610c03460fc1c3626805808f03824220346352c1cf4b000177b780914b100297b880c24b300087ba80814bf00247c680da4c100257c881221f242e2468802865600351f2c2f14f5840a507841350584114f9840e4f7840c4f6840b00013184af51ff4394e6739888e30d44346000c2370d4c23900a9e1c0438d48012cd450e00d410dbcd3f0db4d3d0db0d470da8d430da0d3b0d9c7c70d3823b09d0d4d0bc80004c613054af50e535287c808f0382000c23900a82370159e1c07fddc1050823b09d00004c612bd351423c0e0000308e402a08dc05678701fe770414108ec27400013184af4d4108f036f000c23900a82370159e1c07f5dc1050023b09d00004c612bd34fc23c0db400308e402a08dc05678701fc770413f08ec27400013184af4d3d08f036c09787c303f87bf03847bd03807bb037d88603c183e02a0238000c2370159e090ae1dc1043423b09d00004c152bd351c7c81f1823c0da825e1efc0e11ef40e01eec0df62180f060f80a808e000308dc0561f0c44778242b7770410c08ec274a31419100013054af4d431f207c608f0368003c7c50c047c30c007c10bfc7bf0bf87bd0bf47bb0bf07b911187cb0bc68c5064400034ec7c81f1823c0d9c0131aac30b1a9c27f1a7c21f30b40d130a40b630840b5740818430b8194352435f1f1c34e08f43461aa412d1a940fd1a8c0fc1a840fb5e041c10488000047c0390474145729c1d19a44014238408a001c02d1f242e2048400530c400d352c1cf468802865600355c943661abc0021ab41d09eac02f4f5840a00013184af51ff4395088399ce62238c3510d1800308e402a08dc056787010e77040d208ec27400013184af50e54220d4908f035f012cd490c1cd471124d450c18d431120d410c14d3f0c10d3d0c0cd3b0c08d4d0bca8c5064400035287c708f034e002c58d0d3458f0d4858b0cf45890cf10cc018d09c00c9882009985200745870ced301001d2d100110a00135f1f0725eef03cd856006199c008196c00552d500251e601bd1b60155ef304857690d39739067197000706aa004d1ba0d7c6a70d1869f07485850d745910d6800903710c9068d0990189091032908d02647c6003c7c3032c7bf00c47bd03247bb02247c501407c1013c7b9013987f015d84f008984700e984300d189a01612c0005dede02452c400a5ee203092cc0021eea02052fc0091f1a0368593003a691005000700b46a103ec6a303f06a503f46a904b57810704122000011d0514121001411f00e5ca70744c3100351a200a195800d57250d986af00086ad07427ab00bd41b10493eb0bc13ef103c7cb0bc53d6102941610453e610393de10313da102c0004c611ff4395088399c8e31f2035108f43460ce06a108b80005c946ae1ab036605986aa004c6a904b46a503f46a303f06a103ed73c00ac6a70d1869f074978107046af00086ad07427ab00be6910050009037000047fd1ba4394e67238c7c70d4423d048c0060d7c0112c442482c2c2442c343882c243872c4c03f2c3c0526f3425f6e5425c6e843d06fa018a0010001000c1bc42742db2c1c0c4599c06d2c5400a9a4401400010e54321098424108c1614008001835d0044b1310d8b1110d4b0f10d0b0d10ccb0b10c8b0910c4b0710c0b1500280009a40591002035a00040050b60003044164a076161f0254000432109d163c00800183520044b1102d0b1300fdba003a9be8062800400040030440b0f055cb0d0558b0b0554b090550b07054d667025961f0a30b15002a6910050000439509d1634008001834d0044b0f055cb13114cb111148b0d0558b0b,
0x165c001c7bc800946e802b4b500185cf412b615c04d4fbc40f00010a0399c8e31f1c6ad0d4423d048c22f0044b0d064cb0904ec58a002dba406ec5870cec00700585930038b1500285910d680009a410a14230b122c40b0e2c28b06163858c162058400200030898193162800b163c0f72c300112c2c13a6e80111162433c42701635ce005546dc1f02c4417a2c2413b6e901bb5888207161c33b428012b5cf002b46ec1bc08e000308dc0ef621c25e1f1c1a71f0c2b41efc2971ef42961eec26835283824af00064c10025399801b7c881222c5400a2c1c0e32c3c0522c4c03f6fa006e000800100141a8164c00e164435a161435d001c01642341d95ca40bd469809b65700d942441da5cb411546a80b3658011f42640de5cd405d46c803365a0120163418a9a440f500241d343241dc5d9414a47881736660190238802c23640a0235c09f234c0cd236c0ce23740a1235409e238408c23942bd0d5c01266d410f237c0cf656003508ec2744f5840a50cc3f5239c40850584114f9840e4f7840c4f6840b5078413a3141910001edb4c610e542207c81ab435108f0123084c0044b400717bbc0f3775007c65b00154fac2f000011b7399cd4b238c35108e41f00025ef304852d401c99700071dd803513ef103c00046ece67352c8e30d4423906f000b163c1d8162c0dd1624197161c160592c2d8586c2d5584c2d1583c2d000010c842610904230592164058c161000506a00112c442482c4c03f6f3425f6fa018a0010001000c1bc2c3c1572c341562c2c1552c241542c1c153599c096001c0162c5400a000269043950c81634008062800308dc04008e406b60fc12e62680b208ec27400013184af50e542207c708f01a7004c6a1025c6a501306a907746a304b06ab00dc6a700d869f00f972902f5735017576d04697800124122000011f0ce411d00697250d9812100146af0008c3100340009ea91fe47ad1b3469d1a343946ac06980131a840971a9404c1aa41dd1a8c12c1aac0371a9c0361a7c03e5ca40bd5cd405d5db411a5e000490488000047c339047401a5c943661ab41d630c400d1abc00204843ee9eac15247fc25847a825446c82c646982c3468808d43900d0422008a3990213238002c238c10f4af0006399801b23942bd237423a2364239235c23823542377cdc2727c881227ba80817b7809165600350d4001f0d5c3700d4c082237c1a8236c1a7234c1a6239c408a31419150cc3f550784134f9840e4f6840b4f5840a0d544030001edb66d410f0ed81230b80c2d031cc290318c21031572408bc0009ea91a342246ad0758346398c308439010f9eac02f47f8242468802865600354b000177b780914b100297b880c24b201867b982ef4b300087ba80814bf00247c680da4c100257c881224c6400c7cdc272a77c3e350cc3f5507841350584114f9840e4f8840d4f7840c4f6840b4f5840a00019b54af4e67238c351043c0112c4c1782c441776e6010f0010001000c0692c3c1572c341562c2c1552c241542c1c153585c226582c12a163000b163c30f162c24b161c24a16141d6164435a162438100242494340235426029942503584230298422012e62180ef613820f61283f0610826660f804008d800308e402a78700e8352834e1f181f01f0c2b41efc2971ef42961eec26808f43872c5400a164c00e9a44014001c0eb1f242e208ec27400027aa4c613054bf52cd4b252c54b052bd47fd1a3439010f000c23901ac237010189a04d983f03f823b09d00004c612bd1f0c23c0ad000308e406b08dc040626813560fc0e108ec27400013184af47bf08f0297000c23901ac237010189a04d183f038023b09d00004c612bd1ef423c0a5800308e406b08dc040626813360fc0df08ec27400013184af47bb08f02680044b1305e0b1105ddb98043c004000400301a4b0f055cb0d0558b0b0554b090550b07054d617089960b04a858c002c58f0c3c58b092c587092858507585910d685890e0400909250940ad508c0ad10880349dcc0baddc409a1dc002a184b0d5d8430a5d83f067c7c4003c7c10a587b907c109807e90d00944d48012cd4b03a1dd0023de0803c1e1d00a8238000c23703bd84f0ce988709785930038b15002a691005000703acd3d0db0d3f0db4d410dbcd450e00d3b0d9cd430da0d470da87c90b887cb0bc4d4d0bc823b09d00009ea93184c152cd4b252c14af51ff468d0e41f187c21ef87bc1ee823c07c00112c4c1782c441776e6010f0010001000c0692c3c1572c341562c2c1552c241542c1c153585c226582c12a163000b163c30f162c24b161c24a16141d6164435a1624381002424942502b542302b442200d277302eb771026877000a8612c356610c29660fc19e164c00e2c5400a9a44014001c0eb00012c94b052bd43910d14264d491f042390a5800100140bb000c06959980af582c15e001c0eb00010e4422458f002030f000400502ec00301a5666021960b065800703ac0004391089,
0x1426058c162800800142130044b13091cb0f0919ba40448b0909d4b0710b962301d8b1500280009a410a12c40b0c2c285870020005077000100142de000c110594822d587c09500010d0427458f0020006076800100142de000c1105948199587c08400010d042745890020006076400f1f141a11f041a01ee41691f0c0cb1efc0311ef40c91eec08961580181f1c22f61fc057613c022611c03a610c03408f02d94b540097bcc12165c001c46e802b5cf412b428422616242132c4c03f2c3c0522c1c0e36fa006e000800100141a8163418a161435d43241dc42441da42341d942640de164435a5d9414a5cb41155ca40bd5cd405d00241d304883b6164c00e001c01642241d630b40c730a40c630840c59a440f51ab01a647fc02347a809d478817346c803346a80b3469809b238802c4bf00244b300084b100294b00017237c0cf236c0ce234c0cd66802167c680da66601907ba808165a01207b880c2658011f7b7809165700d96560035235409e235c09f23640a023740a1238408c1f242e24af0006399801b23942bd0d5c01266d410f1f2c2f14fbc40f239c408507841350584114f9840e4f7840c4f6840b4f5840a50cc3f5a31419100027aa7b6d1a34394351069800f1f142881f042871ee42251f0c31d1efc2861ef431c1eec31b352c1bc08e000308dc2b51f1c2724af00064b30008399801b23942bd0d5c01266d410f7ba80811f2c2f108ec2744f9840e50cc3f5a31419100027aa7b6d1bb42208e31f206ad0d4423c0b6433a1f0c0fe1efc0e11ef40e01eec0df613820f60f804000012cd4af47c81f182370ad400308dc04008e41bc60fc12e352834e4af0006399801b23942bd0d5c01266d410f08ec27450cc3f5a3141910001edb46ed088238c7c70d4423c09c800308dc04008e41f060fc12e352834e1f182b51f0c2d81ef42d108f42724c240217c9c404669037a47b83eb5dc43514c040074b4400443543d87c7c1c97bbc0f36f6438e667002065b00152c30011479806f46d80552c442af5da419d5ce41636f543d543342d9427433c2c2c21b2c2421a5948199593c22c4af00064b000177b780914b100297b880c24b300087ba80814bf0024399801b7c680da2c5400a43442945db411a47a809d66802162c1c0e32c3c0522c4c03f6fa006e000800100141a8164c00e164435a161435d001c01642341d95ca40bd469809b65700d942441da5cb411546a80b3658011f42640de5cd405d46c803365a0120163418a9a440f500241d343241dc5d9414a47881736660190238802c23640a0235c09f234c0cd236c0ce23740a1235409e238408c23942bd0d5c01266d410f237c0cf65600354c6021308ec274508c414506c4124fac2f04f5840a50cc3f5239c40850584114f9840e4f7840c4f6840b5078413a3141910001edb43950881f206ad1624351048c2130ad4d470da8d430da13040095f2204887bb0b407bf0b552bc00192d10010e66006c8e50af435700499b5043deef03cd96c00553eb0bc14330fd68c5064541e104c0007b6d1b743408e31f207c61f087bc0d4423c0ad400308e426b08dc040620836460fc0fe08ec27400013004af47c308f02d8000c239084023701018520a6983f038423b09d00004b412bd1efc23c0b5400308e43fc08dc040622836960fc0e008ec27400013084af47bd08f02d1000c239084023701018520d8183f037c23b09d00004b412bd1eec23c0b4004b35143a734fc3a5352425135043b234f43b0352c1f0774008f78200f008e000308dc0ef613c33a621c25e4b300087ba80814c100257c8812234ec36735342f208ec27450784134f9840e00011b74340e673518d42238c7c81f187c21ef87bc1ee835108f02b5003c7c504c47c104c07b904bc7c702c87c3032c7bf00c47bd03247bb0225852007589b100587f015d84f008984700e984300d07cb0bc40004c652fd4b412cd4b152c143947c808f427203cd96c0055eee00111b601552d00075739058d85300c909d0cf058808990a008bc7c6003c7c3032c7bf00c47bd03247bb02247c501407c1013c7b9013987f015d84f008984700e984300d189a016023c084d2c0005dede02452c400a5ee203092cc0021eea02052fc0090e66006df1a0368b07038cb0f0148b1300fdbe801b8002000400506a059300385910d685850d74007005908d076572902f51a6026d95c0365091076972d04551aa02cd960047d099037973501751b200cd968048058d062a69103d4009074d0c9077176505291e205cd99806408e200b08d902808d7027c8d303348db03388dd02848d502788e102308e50af435700499b5043c8df033d95800d53eb0bc07cb0bc53d610294330fd48e7102141610453e610393de10313da102e8c506440007b6d31843950881f206ad0d44123084c1cc2c28226162800b164c00e164435a161c33b001c016163c0f758882072c4417a6e901bb0002690428508c2c48b0e2c1858c162058400200030898121,
0x123908e21ab0353002026f0d506a009bd088069d89a02c8d4a0e087c60a587c90b8930400952fc00912cc00212c806192c0005d2bc001823d070df220251f1a036deea0179ee60851ede0301eda01299a105d599907a1969078d9650dd995d05b1959033812100146af0008c3100353190031f37007941e104d41610453e610393e210353da102d3d610294330fd40009eaa690468d0e5399c8db1ab035300202de0d506a009bd088069d89a02c8d4a0e087c60a587c90b8930400952fc00912cc00212c806192c0005d2bc001823d070df220251f1a036deea0179ee60851ede0301eda01299a105d1999079d96907899650dd595d05ad959033412100146af0008c3100353190031f37007941e104d41610453e610393e210353da102d3d610294330fd40009eaa690468d0e5399c8d31ab035300202b400b08df0dd08db0dcc8d30dc88e7102000065848e423888e023708d823588d40a6c2de479c02046ec01c46dc01565b403b65c403c6674074047401a5c943661abc002506c4124fbc40f4fac2f000027aa9a411fe468d0e5238c6ac0d4c0080a5c2de479c0d546dc07c46ec0d447fc1cf352804b351c1f9350c1f8352410e78140aa7754071774008f7764072787402a08e0003613c33a08dc2b534ec3674b540097bcc0411eec2d01efc2d54b440047bbc02e1f0c2d84c040077c7c0421ef42d14c240217c9c07534f436c34fc36d350436f35143804c6400c7cdc01e0d4801f0d441a61f242e24af0006399801b23942bd0d5c01266d410f047401a5c943661abc00235342f208ec27450cc3f5a3141910d54403508c414506c4124fac2f04fbc40f00027aa9a41edb4b351a343947c61ab023c00202960004005084c0030abc58d0d3458b0cf50cc067509c058d09903790a004ad76801bd73801550d10a51735017573c00ad1e703551b701f11ea07ed1b202dd1bb0351e0502a9dd501c5e0803c1dd0023ddd901c8238000d84f0ce988709782370ad47c7069c1220ed90890758c2d031cc290318c2103147bb09a07bd0a587bf0a5c7c30ad0d4a0e087c90b880070058b15002823b09d00009eaa6904c613054c012d44b412cd4af51a343946ad08f000809a002c237c176236c175234c17466800947c8c25447ac2944340213162c33d4264062613c0224b300087ba805e65a43101ab02de479c2c946ec25346dc2c847fc258399021e238c2ef0010001000c2af0474145352c0e6163434d729c1d177040d22c5400a001c01643300634270032428004d422408800240dc35201299a440831f1800f1efc0451ef40381f0c29b1eec0441f140501f0404f1ee404e6208026614801d615801860fc1c36268058235409e235c09f23640a023740a1238408c30c400d1f242e24af00064b440047bbc02e4b540097bcc0414c040077c7c0424c6400c399801b23942bd7cdc01e0d4801f0d5c01266d410f0d441a6239c40850784134f9840e1f2c2f10d5440350cc3f5a314191506c4124fbc40f4fac2f000027aa7b6d1a3439423d070c02c237c1e4236c1e3234c1e2235409e235c09f23640a023740a123942bd0d5c01266d410f239c40850cc3f50001edb65a48e22380310084c58b0cf50990bad0d10b801220ed8c2d031cc290318c2103146ac0b791e700811bb00711b700551ff008d96d00ed97100f199d01d058d0d3411d0515ca70744c310035089022183f070c0040004007005800903700030abd0a0013509c00c90cc018cb15002a691020c7c6003c7bb01107c1013c7b901387bf01158820099301001df1f01087c90b892bc00187c30a6d85600612d50025ef301047bd00e185200752d10011eef00b87c5014189a01613190030e66006c8e50af5f370078352007c35700499b5043c3510698355100d4330fd68c506453eb0bc13ef103d41b10487cb0bc40009ea9edb468d0e5238c23d0bbc05e7bac00865a40334b3402246cc05d61380625cd00de4f9840e0001099399c8e31f1c6ad0d4c23d048c2eb0251f2300959a1027530504711eb0a51886026941e104c0009ea90d1399c8e31f1c6ad0d4c23d0b800131a940981a840871aa40f91a8c0611aac0371a9c0361a7c1d25da006f5cf002b5ce00555e000490488000047c3395c9436604840051abc00230c400d00027aa9a411fe47991ba46d91a343946ac04700080b7811a04883b65db029430b40c730a40c630840c500027aa47ad0d11ab42940660584002d622044858f09dc5890869ba504ecb08004458707705930038b1500285910d680009a410a12c48b102c38b0c2c28b06163058a00200050b640112c341ee2c2c13a2c4417a2c2413b2c4c03f2c3c0522c1c0e36f402da6e801116e901bb6fa006e00010e543350a14274b14000c2af0044b0904ecb1305e4b0f06adba40449ba003a8b070311623066161f0584584002c5870770b110abcb0b0e30b0d06a9bd50f59b9d06e85930038b1500285910d68589076458f076800700580009a410d0428509d,
0x1428012b42701635da006f5cf002b5ce0055479c02046ec01c46dc015238826f621c25e1f1c1a7352435f04883b642241d630b40c730a40c630840c51ab01c12c5400a001c01665b403b65c403c66740744b540097bcc0414c6400c7cdc01e1eec2d01efc2d54b440047bbc02e1f0c2d84c040077c7c0421ef42d108f41c34c240217c9c07534ec2781f242e24af0006399801b08ec2745078413a314191508c414506c4124fac2f050cc3f54fbc40f00027aa9a41edb468d0e5239035300201a7012cd4b02dcd4707e4d4307e1dd0023c238000c2370ad52cc00211b30695eea0178d3d0db0d3f0db4d410dbcd450e013190031f37007984f0ce87c30b61301001df1f01087bf0b547bd0b453090085f2701d47bb0b412d10011eef00b8d4d0bc823b09d13e610393eb0bc1423105141b10494330fd400065a12bd399cd4834e88e31f207c60d4c23c09e402c237c176236c175234c17466800947c8c0254c142684b300087ba805e65a43102354064236406565b403b235c06665c403c23740676674074238408c66d408208f41c34b440047bbc02e4b540097bcc0414c040077c7c0424c6400c7cdc01e4af0006399801b1ab01c1239c40850784134f9840ea31419150cc3f5506c4124fbc40f4fac2f000027aa9a41edb468d0e523908e20d4c00809bc1a67b680f14f5840a00027aa468d0e50d441a6002c58f0d4858d062858b0cf45890cf05850b6c5870ced0cc0a910a00a8909c08f10c90a8d0990a850910a8108d0a7c007005859300385910d6995d030596102ad969024996c01cd970030d99903d199c024d41b104941610453ef103d3eb0bc13e610393de10313da102c0009a410e52384357002023c002c58f0d4858d062858b0cf45890cf05850b6c5870ced0cc0a910a00a8909c08f10c90a8d0990a850910a8108d0a7c8e000b08df05c88dd04e48db05c48d305c08d904e08d705b88d5040999c024d99903d1970030d96c01cd969024996102ad95d0304356007c35309bc8e309ec8e50704d4a09e435103c5edb09e8007005859300385910d688e7102141b104941610453ef103d3eb0bc13e610393de10313da102c355100d3d610280009eaa690468d0e51ab0008070402347f829766d40820d4801f0d5c03d0d440f139942c27b6c27a50cc3f50d544034f5840a00027aa9a411a343948e31ab000809ec29747fc023238826f0d4801f0d5c0120d441a666d410f0d5440350cc3f500027aa9a41edb468d0e51ab000809e802347f829766d40820d4801f0d5c03d23881d239942c20d440f150cc3f50d544034f5840a00027aa9a41eda468d0e535286ac002027902e5edb070d2bc070983f05a023c0d9c7b8003c7c70c087c50c047c30c007c10bfc7bf0bf87bd0bf47bb0bf07cb0bc68c506440009ea91a34394e6734ec7c809e004b35241cd351c27e351427d350c27c350427b34fc27a34f427934ec27835342f2a3141910000d4a1f2421e012cd490734d4709f8d4509f4d4309f0d4109ecd3f09e8d3d09e4d3b09e07c8087a8c50644d4d0bc80009ea8e6435288e207480131aac2931a9c2925db03e947ac14478241c7621809a4340213162c33d4264062613c1c5774005346c82e45cd42961aa412d1a940fd1a8c0fc1a840fb1a7c1d25e041c104880000010001047c039000c2af163434d729c1d14330063428004d427003242240881f1800f1efc0451eec0441f0c0431ef403847f805c1f140501f0404f1ee404e62080bf61580ed61480a9787026e626811d60fc26408d800308e42651f241ce77000e6048400530c400d001c0162c5400a047401a5c943661abc00208f40304af416a65640f24b3405a65a40924b4004665b00734b5005165c00c34c0005b66700934c1406866841504c6004766d00120d5806c39980ae396c15b3954126396415a3974127397c15c395c1593984128398c0ac399405f1f2c2f108ec274a314191a77c3e339a440950cc3f55078413506c4124fbc40f4fac2f04f9840e4f5840a00027aa9a411a34394d4b23946ac00201c1004c6ab0d206a70d1c0005cd46ae1ab06a81a906a21a8069e0a580ae399c06c399405f398412839741273954126239026f398c1b9397c3c139643bd396c203395c3bc0d5c0737cdc01e7c7c0427bcc0417bbc02e65b403b39a4409a77c3e34fac2f050cc3f5506c4124fbc40f00027aa9a411a343948e21ab0353002026f0d506a009bd088069d89a02c8d4a0e087c60a587c90b8930400952fc00912cc00212c806192c0005d2bc001823d070df220251f1a036deea0179ee60851ede0301eda01299a105d999907a596907919650ddd95d05b5959033c8de00b08db0b788d30ad13190030e66006c12100146af0008c310035f3700788d501908d9019596d00ec8d7019997100f08dd019d99d01d08e102319b5020941e104d41610453e610393e210353da102d3d610288e710228c506454330fd541b10493ef103d3eb0bc00009eaa690468d0e5,
0x10f8e8c506440003998e6407e023c002444e9a4405900010e52384357075802c2394371237c0cf236c0ce234c0cd238408c2374067235c06623640652354064656004a66d4082667407465c403c65b403b239c4084f5840a50cc3f5506c4124fbc40f4fac2f00001eda4af10e52388353073c1f91a940981a8c0615da006f5ce0055479c02046dc015667407465b403b0d4801f0d5c03d1a7c0fa1a9c1641aac166506c4124fac2f00d54403000173d39908e31ab86ac0d40123070c1f91a940981a8c0615da006f5cf002b5ce0055479c02046ec01c46dc01523881c31aac0371a9c0361a7c03e5e000490488000047c33947fc1cf047401a5c943661ab41d300201a79a441d6399801b667407465c403c65b403b23942bd0d4801f0d5c01266d410f04840051abc00230c400d0d441a6a314191506c4124fbc40f4fac2f00d5440350cc3f500027aa7b6d1a343941a700a8238000de1c04382370ad4d4807e07c7096173c00ad1bb087d2c400a52cc0021ee20721eea01799610a6d9690c4023d070c8d502788d7027c8d902808dd02848e102313190031f3700787c90b892bc001869f00f86a700d86ab00dd7800124122000011d0068121001411f0ce4c3100357250d986af00086ad074c008069e6910758352007c3510698e66006c8e50af435700499b5043d1ff073c23b09d13de10313e610394330fd68c50644355100c0009ea9edb468d0e523881c307e46a302c06a5013172d045573501751aa093d1b202dddc809a5dd00638236000c23901acd4a0d3989a02c823b09d00005cf53184b352c543947c71ab86ac1aa86a61a7823c048c2580fd98560688236000c7c607e023901c8d490439dd80351e1d0170d4a0748e65094c23d070d2d50025ef301051ff073d0a001f9623066059300385870180589021458b021858f02bd66702f0008069e6910758352007c3510698e66006c8e50af435700499b5043c23b09d14330fd68c50644355100d3ef103c0009ea9edb46ed1a343948e2087c00b164432f163432e16141980001623164858e16285881618198004c6a905946a1021c0005cf46ae1ab06aa1a986a41a8869e07e421f479c0d546dc07c46ec0d4352804b351c1f9350c1f878140aa7754071774008f776407208e000308dc2b54b300087ba805e65a4310238c258613c33a238408c4b540097bcc0411eec2d01efc2d54b440047bbc02e1f0c2d84c040077c7c0421ef42d14c240217c9c07534f436c34fc36d350436f351438008f41c34c6400c7cdc01e34ec2781f242e24af00061ab41d300201a79a441d60d4801f0d441a6399801b23942bd0d5c01266d410f47fc1cf35342f208ec2744f9840e50cc3f5a3141910d54403508c414506c4124fac2f04fbc40f00027aa7b6d1a34394d481f181f8087d1e700811bb00711b7005596d00ed97100f199d01d06ad074c008069e6910758352007c3510698e66006c8e50af435700499b5043d1ff073d4330fd68c50644355100d41b10493ef103d3eb0bc00009ea9edb468d0e535208e31f182580748d4b073c8e3008ce6509613190031f370078352007c35106992bc0018e66006c8e50af435700499b5043d4330fd68c50644355100c0009ea9edb47fd1a343941cf0ed8123074cc2d031cc290318c2103140009ea86ad00241d3004c6a502606a1021c6a903e46a301846ab0c2c6a709fc69f087d76801bd73c00ad7380154c2d0344c2902d8c2102d41220001d02061011f0ce411d0068c2e06517250d9812100146af0008c3100348e102319b50208e6306e5f3700794330fd40009eaa69047f91e646e91b6468d0e535207c61ab0353087c0131a940981a840871aa40f91a8c0611aac0371a9c0361a7c03e5da006f5cf002b5ce00555e000490488000047c339479c0d546dc07c46ec0d447fc1cf352804b351c1f9350c1f878140aa7754071774008f776407208e000308dc2b54b300087ba805e65a4310238c1d6047401a613c33a5c9436635242181f1c0831ab40f504840051abc00230c400d238408c66d40824b540097bcc0411eec2d01efc2d54b440047bbc02e1f0c2d84c040077c7c0421ef42d14c240217c9c07534f436c34fc36d350436f351438008f41c34c6400c7cdc01e34ec2781f242e24af000635342f208ec2744f9840e50cc3f5508c414506c4124fac2f04fbc40f00027aa9a45edb468d0e5399c35307580131a840871aa40f91a8c0611aac0371a9c0361a7c03e1a9404c5cf002b5ce00555e000495cd405d048800046c8033047c33965a027947fc02346ec01c46dc015048400530c400d65b403b65c403c66d408234ec2781f242e21f1c0833524218047401a5c943661abc0021ab40f550cc3f54fbc40f4fac2f000027aa9a452bd468d0e5399c8e30d4c23c075808008e0003774005308dc0ef4b3426835283824c100257c88094668409d47ac2944340213162c33d42640de5cd405d46c803365a02790010001000c2af163434d433019d,
0x104ad1a206151e703551b701f11bb0351dc002a1e0502a9dd501c5dd901c8238000c237010183f067cd4a08147c90738d450e00d410dbcd3f0db4d3d0db07bd0b447c30b607bf0b5423d056c7bb05652fc00912c0005d2c400a52cc00213040095f1a036dede0301ee20721eea0179f22025199907a995d040d961078196905bd9a108fd0c90b5d08d0b3d0910f2d0990b510d10f501210015ca70744c3100350a1038997100f12d10011eef00b92d50025ef30105301001df1f01093090085f2701d53190031f3700792bc0018e66006c8e50af5eda0128352007c35700499b5034035100d5959022972506786af000a7ab009e691016423b09d141610453da102d3de10313e6103941e104d3d61028355100d4330fd68c50645423105141b10493ef103d3eb0bc0000594964a586961258390e442208e1000c1ce05a07c704b800060fd0881f207c21ef87bc1ee819f004c6a502606a301846ad04ac6ab05986a905946a705906a1021c69f03e976801bd738015573c00ac00047991ba46d90a01ab812304ac3381ab428d1a8422e000172542206ae067800f1f1419f1f0419e1ee41681f2c2f1000183f1f207c61f087be1ef07ba05a008f77441fa08e0003352004b34ec367613c33a08dc2b5351c36a350c3681f1c34e1f241ce08ec27435342f200013054b352bd4260d4a3510d4034f8d3c1f087be1ef07ba08f020505700001f2423c073821e352c1cea31419100007c908f015c04ac6ac07e46ab05986a7059069f03e973c05686a30eac6a50ed51b302c51e601e11ba01dd1b604051ab040012302b584f008988200998560061852007584700e87c80e1c12100146af00080009ea93184c012fd4b512d04b352c54b050e4428023d056c010309413d309c0a530bc10b30b410a30ac17d30a4109308c0e530841b272bc08e72dc06a72f807f04780000474118048400530c400d00027aa5cf11bb46c91aa4280122056803408f02d0610808900012d04b052bd1eec1590004005081400301a40006e3160a422400800181280044b130aa8b110aa40006e34b142c38b0c2c28b082c181270044b130aa8b110aa4b0f0aa0b0d0a9cb0b0a98b0907b1b8c0814004000400301a4b07031160b0654b1500280009a4108916140080018126000c23703b423905312d401452c101ec23d00c1970030d95d030435601b0e6602b8e65017ce6302b0e6104a0e5f0570e5d049ce5b056ce590568e570564e5504998420225857011023b09d13ef103d3da102e9df0f8ce69102400023947bb02b800f1efc0451eec0441f0c0431ef40381f1c1371f140501f0404f1ee404e62080bf61580ed61480a9626811d08d800308e426577000e6439421f4af416a65640f24b4004665b00734b5005165c00c34c0005b66700934c6004766d00121f241ce08f403035281d2238c03d0d5806c39980ae396c15b3954126396415a3974127397c15c395c1593984128399405f398c0ac9eac23c1f2c2f108ec274a77c3e339a4409a31419150cc3f5506c4124fbc40f4fac2f04f5840a00011a3239421f012cd470aecd430ae9e1c047989b0960d450eb87c3032cd3f0e847bd03247bb0224d3d0e80d410e987bf00c5e01053d87f063ddc9036184705358430531dc503b1dd1020184f01c0238000c23708f0d3b0d9cd4908607c7020cd4b08647c9072e690009c23d00c12c101ed95d03052c5022d96102ad2cd016996902492fd027199903d1318011d9b4004835601b0e6602b8e5b056ce550498e590568e5d049ce5f0570e570564e6104a0e65017ce6302b0d4d0bc823b09d29df0f8ce6910254330fd541610453e610393de10313da102c0009eac8e508f000f1f140501f0404f1ee404e1f2c2f1000189b1f207c61f087be1ef07ba096000f1efc0451eec0441f0c0431ef40381f140501f0404f1ee404e62080bf61580ed61480a9626811d4b4004665b00734b5005165c00c34c0005b66700934c6004766d00120d5806c39980ae396c15b3954126396415a3974127397c15c395c1593984128399405f398c0ac1f241cb1f1c0839a400271f2c2f1a77c3e339a440950cc3f5506c4124fbc40f4fac2f000027ab239423708f000b1644289163c15e163412a162c196162415d161c0f6161419558280ba00201c1164c00e42240889a440831ab41d01f1800f1efc0451eec0441f0c0431ef403847f805c1f140501f0404f1ee404e62080bf61580ed61480a9787026e626811d60fc26408d800308e42651f241ce77000e635281d2238c03d08f40304af416a65640f24b4004665b00734b5005165c00c34c0005b66700934c6004766d00120d5806c39980ae396c15b3954126396415a3974127397c15c395c1593984128399405f398c0ac1f2c2f108ec274a314191a77c3e339a440950cc3f5506c4124fbc40f4fac2f04f5840a00027aa468d0e5239421f02b8e6302b0e6104a0e5f0570e5d049ce5b056ce590568e570564e5504988e4006ce6910269df,
0x10040c2706ccc230394c2f05ecc2d0420c2b041cc290418c2506c1cea0701cbe01fdcba045cc210bdd7690a4173d03e97390588c3100340009ea91e746ed1b7427069f048811f05e00112c4c2452c3c2ad6e7025d2c1c0c4586c1b5161000b2c441ae2c341ad2c2c1ef2c241ac162c0861624085161c0606fa41bd599c0bb0010001000c17743201ea66600db7c6c0244bf405761f8132426016f47880be65a005e739817e7bac00830a8010163c4544b3402230bc39930b439830a439761380b173a81c046c83b5309c1253094124308c12330841585da4098001c016164c00e2c5400a30c400d164435a1634153433423e66740740478000048c0ad048400504741541abc00246d810146e8077479807847f80cc62680581f2000f1f1c032427410465b403b1ee412f1ef40381eec04461580181efc04562080261f0c0431f141311f04130614801d08f01459eac0279a4405942840e265c403c4b440047bbc02e4b540097bcc0414c040077c7c0424c240217c9c0754c6400c7cdc01e4af0006399801b23942bd7b6804a0d4801f0d5c01266d40d00d44035656408a50584114f9840e4f5840a0d5440350cc3f5a314191508c414506c4124fbc40f4fac2f01f2c2f100010e442208e11ab06a500201770cc058a06d4589075d64a0b5d61a0b5000043250991648590163858c000c17709d4586002cb080044585057cb0b07b4b1305e0b1105dcb0f0ab0b0d06a4b070e11b900f25b980f3560e0b3c0020004005061d094069108c040d964085195c0301ee70619edf005d2c90fcc58f075458b0890589088d2c100d184a0d64c2f042d84203fd1ae0f7dcbe01fd1a60ea97300a3973d05546a0056c00700585930038b1500285910d6858d054c6a3067c11e000012302b4121001411d05506af00091b604051ba01dd1e601e11fe033189a01607c8003c7c700c909d041196d00ec7b904bc7bd00e07bb011185600607bf011588200987c3010c7c504c47c104c1852007423c05167ab009e69101650a1038997100f12d10011eef00b92d50025ef30105301001df1f01093090085f2701d53190031f3700792bc0018e66006c8e50af5eda0128352007c35700499b5034035100d595902293e210353da102d3d61028355100d4330fd68c50645423105141b10493ef103d3eb0bc07cb0bc4000439108823846ac1a9069e002015b002c5870ca45850ca0000586c592164058e163058a16201b50044b13090cb0f0aadb90061cb07031160f057c584002cb1106b8b0d06b4b0b07bcb0906b05870181be906f566702ec5930038b1500285910d680009a410e4423458e163058a162000800141870040c2706ccc2f05ecc2d0420c2b041cc290419cea0701cba045cc250becc230be8c210be576908cd7390184c3100340009ea91e746dd09c1a8c122047c19f004c6a90c286ab055c6a70558c2f042cc2d0428c2b05f4c290424c230394c2106c9cbe01fd73d05546af00080009ea91bb42806ac1a906a21a8069e048811f056c010309c440309443f30c400d00027aa30b8c2c30a8c283088c201aac1570040c2710e4c2510e0c3100340009ea8c2e30b0c2a30a0c2230806a705581f91aac1661a9c164000173d1ab86ac1a906a21a78155004c6a502606a301846a905946a1021c6ad077c6ab00dc6a700d869f00f97680835738045973c0461780083800047fd1e746ed1b743906ae0474154000012304ac11f00e411d05151e703551b701f11bb03511a21060d4a012cd490348d470434d430430d3b06d5dc002a1e0502a9dd501c5dd901c8238000c237010183f067c7c90570d450e00d410dbcd3f0db4d3d0db07bb0b407bd0b447c30b607bf0b541210015ca70744c31003572506786af0008d4d0bc823b09d00009ea93184c213004b512d04af50a0422023c0514000047c0390474145048c12b4688185479c0d546dc07c46ec0d477000a878140aa7754071776407208e000308dc04060fc19f35282051f2415c3514380350436f34fc36d34f436c1ef42d11f0c2d81efc2d508f415b1eec1594c100254bf00244b300084b100294b000177c880947c680db7ba805e7b881c87b780c0668423f66641ea65a416f65841e0657410343443d743243d1426425d42443cc42341876f5438d6f3438a6e742456e543836e442432c480112c441ae6fa41bd0010001000c1ce5c9419e4af00064c6400c4c240214c040074b540094b44004399801b23942bd42840e27b6804a7cdc01e7c9c0757c7c0427bcc04165c403c7bbc02e0d4801f0d44035656408a729c1d142241286e341272c3c1572c341562c2c1552c241542c1c153594c335592c331586c32a584c323583c31f582c12a001c0162c5400a04840051abc00230c400d9eac0279a440590d5c01266d40d008ec274507841350584114f9840e4f7840c4f6840ba3141914f5840a50cc3f5508c414506c4124fbc40f4fac2f00d5440300010e4238458d0020153000011f00e411d0514123,
0x104786a30ead89b096011c00011b602e11ab034d1b3014c7c301e87bd01e411f0519dd4046ddc90361dd102018870241ca60390238000cc2e065023702a47c708d07bf0a6812300657250d987c905707cb0bc423b09d08e101640009a418524c653044c052d54b452cc4b111a242750893988d4b35207ba1ab86ac08f012005bc3b51a9008c47980e746e805478101c677600ee620c365615c1a100013014b551ff46c8d4b1f146ae1ab06a208e4122048011d056c3b51a9008c47980e746e805478101c677600ee620c363615c1a000013014b551ff46c8d4b1f046ae1ab06a208e4122048011d054c00f1f141a11f041a01ee416961580ee776405446ec08c1a8c3ab46d80b8775011b614c04f1a943270470000047c10430b40d130a40b630840b574083a847f805c787011e626c25847cc252478c143469c0a746ac0d346cc0531efc0311f0c07a1ef4079784426d780414f77140ec77240d87744080613c070621c09008e000308dc04e1f1c08330bc27342601889a4000e586c28b0484005048c0195c943661abc0021ab41d31f2415c1f2c2f108ec27400027aa4c6530c4c113014bf12d54b452cc4b112c04689089352c7ba164c23c0024050003c7c504c47c104c07b904bc7cb0bc4000614c7c81f187c21ef87bc1ee804f003c7bf01147c3010c7bd00e07c501407c1013c7b9013988202fd85202a589a04747cb0bc40004c653014b447c81f187ba08dc04e01fd1ba015173d03e9dd8053869e004c236000c6ab10f86a710dc6a10875cbf039423903b0c220041dc4029cc2b05f91a60eddce702f8c310034c270295cb701a86a50131735051cc2504f5caf02386a302c172d06f86a90c2812300657250d986af000823b09d00009ea92d54b011e246c91aa4689089352cc2e30b0c2830806ac08f011f04103b7047800030b40d130a40b630840b5047408c74083a81a8c3ab1a943b547981eb46e81e646d81e547f8242478c23d469c23b46ac1e146cc1a5048c1d4468c29e65640f265740c165840ab65a409265b007365c00c366640f4667009366d001250cc3f5506c41250584114fbc40f4fac2f04f9840e4f7840c4f6840b4f5840a000108930c08e31ab86ac0d5c120040c0d0163412a0001666582c0d00c785920340000599960b16300d00040c2d0344c2902d8c2102d4c2f0391d020ea012100146af0008c3100340009ea9ca647fd1e246c91aa46991a24224c2a3098c243088122038800b16442891614195161c0601624085162c086163c0af0001666582c59216300d007e46ab00dc6a700d869f00f973c0461780083800047fd1bb1ab86ac1a906a2047408c002c5930cb45910cb058d0a3058505845870180589021458b021858f02bc000599961f02281a69eac02f4688028238829b23942bd237423a2364239235c2382354237658011f7b680f165600350d4001f23840594f7840c4f5840a0d5440300010e50d5835201a4069439005900008e101640f10d4001f7b6c10f0d4c08266d008c0d5c1d650cc3f50d544034f5840a00010e5238406903e058a066058701d858f025564e044d62201f961e01210cd08f90a1038909d041199d01d197100f196d00ec352007c351040c589022800801a435700499b50340593003a691016541b10493ef103d3eb0bc0355100d4330fd400043908e10164249434023f426016f4230103668021665a012065700d9002006950784134f9840e4f6840b00010e42384351040c01f0d4c03b0d4411f65b010465841e0427004842442d3587c08458481970d5c01266d40d000200690d544034fac2f04f7840c50cc3f500010e42384589022800100140bb000c0695998085582c15d162000b1614126163c30f162c24b161c24a422008a1634153164435a001c016164c00e9a4405900010e4238400801a43b630b40c730a40c630840c51ab015b048c0ad1f2000f1efc0451eec0441f1c0321f141311f0c0431f041301ef40381ee412f62080266158018614801d08f01454af00064c6400c4c240214c040074b540094b44004399801b23942bd42840e242741047b6804a7cdc01e7c9c0757c7c0427bcc04165c403c7bbc02e65b403b0d4801f0d44035656408a9eac0279a440590d5c01266d40d01f2c2f1a3141914f5840a50cc3f5508c414506c4124fbc40f4fac2f00d5440300010e442208e1002008a056c6a505dc69f05e011e000012302b4121001411d05506af00091b604051ba01dd1e601e11fe033189a01607c8003c7c700c909d041196d00ec7b904bc7bd00e07bb011185600607bf011588200987c3010c7c504c47c104c1852007423c05167ab009e69101650a1038997100f12d10011eef00b92d50025ef30105301001df1f01093090085f2701d53190031f3700792bc0018e66006c8e50af5eda0128352007c35700499b5034035100d595902293d61028355100d4330fd68c50645423105141b10493ef103d3eb0bc07cb0bc4000439108823846ac002015b,
0x1238800905642ee7704361399408d4bf00244b300084b00017468c1a74af00067c680db7ba805e7b780c07b6804a66641e865a41e3657416c65640ce9eac1524b440047bbc02e4b540097bcc0414b640e97bdc2154c040077c7c0424c240217c9c0754c4407d7cbc1ca4c540d67ccc2174c6400c7cdc01e0d480690d5c050161c0601624085162c086163c0af4270048587c08a42200ba582c0d0599c0bc50584114f9840e4f6840b4f5840a50cc3f550bc41750ac416508c414506c4124fcc4104fbc40f4fac2f000012c54394e6723888db002415f0bb9dc10d84e6502352fc00912cc00212c0005d1a3069d2bc0019f1a036deea0179ede0301eda0129999079d969078995d05ad95903367ab05492d10011eef00b92d50025ef301052d903a5ef70855301001df1f01093090085f2701d531101f5f2f07293150359f33085d3190031f37007835201a435701405870180589021458b021858f02bd09c012161f022908802e960b034166702f141610453e610393da102d3d610294330fd542f105d42b1059423105141b10493f310413ef103d3eb0bc00004b150e5399c8e2234c009056402c237c16d236c16c234c16b65700c07b7c0174b0415939981f8239423c3994152238c02f2354064236406565b403b235c06665c403c237406766740742384059239c4084f6840b506c4124fbc40f4fac2f000027ab4394353054804f1efc2361f0c07a1ef4079614801d623c212621c11c08f03821eec1594c301b84c100254af00067ca82707c880947b6804a66a437e668417665640cf237802c236c177234c15f2354064236406565b403b235c06665c403c237406766740741f241cb352c219238c02f239423c1f1c0839a400274b440047bbc02e4c6400c7cdc01e39981f83994152509841550784134f5840a2384059239c40850cc3f54fac2f0506c4124fbc40f00027ab4b050e50d4c159013c7bf08d87c301e87bd01e5852007588f0849887047023c0e087bb056530c06e130400952bc0019f2a09c1f220251eda01299a90df59a105d595903387c9072cd4b08647c7020e690009d2d10011eef00b93190031f370078e6607e0e650549426105541e104d3d610294330fd53eb0bc00009ead2c143948db0d4c177013c7bf08d87c301e87bd01e5852007588f0849887047023c0e087bb056530c06e130400952bc0019f2a09c1f220251eda01299a90df19a105d195903347c9072cd4b08647c7020e690009d2d10011eef00b93190031f370078e6607e0e650549426105541e104d3d610294330fd53eb0bc00009ead2c143948d30d4c15f00b08e508f08e300be7aa01408df05c88dd04e48db05c48d305c08d904e08d705b88d5040996c01cd969024996102ad95d03048e101648e710213eb0bc13e610393de10313da102c0004275089163858a16205860d5c0090140070613803108e00031ef804f08dc04e1f1c15f1f0c0431ef4038614816f9a4415135241f6164c0501f2415c770436135281d24c342414bf409c4b500514b3405a4b0407b08f40304c600474c140684c0005b4b400464b1408b4af416a1eec0ae468c21f399405f239002c238c1031ab41d330c400d1abc002048400565640f265c00c366640f46670093668415066a4271235410265740c1235c16e65840ab236413865a4092234c170236c1712374139237c17265b0073398c2c17b6c37066d001208ec274a77c3e32384059239c40850cc3f54fac2f04f9840e4f7840c4f6840b50984155078413506c41250584114fbc40f4f5840a00027aa4275089163858a16205860d5c00901400624260188613c1c5586c1b577400531644457163445146c83b51a901561a8c1661a7c1571a8415f30bc0e4729c1460478000047416447980e746d80b846e80547810211775026a776014e08d800308e418d60f80880484005048c0195c943661abc0021ab41d39a4415108ec27400027aa4c052d54b452cc4b012bc4689089352c7c7164858e1628588161823c002415f0040c2706ccc2d0420c2b041cc290419cea0701cba045cc250becc230be8c210be576908cd7390184c3100340009ea91e746dcc2e1a8c122047c1660040c2706ccc230394c2d0420c2b041cc290418c2506c1cea0701cbe01fdcba045cc210bdd7690a4173d03e97390588c3100340009ea91e746ed1b730b869f048811f055c0131aa430a1aac1571a9c15630b410a30ac17d30a4109308c0e530841b272f807f5cf41551abc00200027aa46ecc2e1ab06a41a886a01a78122047c156026508c0969843071160f057ddc4029c584002d1a60ea85910a1458d0a1269105440004b011bb352cc2e1f1c6ac1a84592163858a162058608dc1220480009057c0131a940981a8c0611aac1661aa41651a9c1641a840871a7c0fa5da020d5ce01165cf011800011e746ed1b71ab86ac04741640ed46a402311e6039d1ba0151e040719dd803b98830a7185705a47b8003c7c5056c7c1054d1fe0171e1c,
0x146bc3a346ac0d346cc0531efc03135242b91f0c07a1ef4079784426d780414f77343f277240d87744080613c070782426c621c09008e000308dc04e1f1c10443342dc42601ba6f441ee6e701aa2c300112c4c1792c440b42c3c1ab42503ce6e800ea001000143401d9424033c000c110398c0ac1eec0ae04840054b1408b65840ab4b2437865944024b3405a65a40924b4004665b00734bf409c66640f44c0005b66700934c1406866841504c3424166a42714c6004766d00121f2415c08f403035281d2238c03d0d5806c39981f8399405f048c019468c21f5c9419e1abc0029eac23c2c5400a5858326587c084593c22c2c1c2762c2421a2c2c21b00240509a44014001c02d42240af238405908ec274a77c3e350cc3f550984155078413506c41250584114fac2f04f9840e4f8840d4f7840c00010e542748e516240b5000c23702fc2390535883018d846032823d00c12c5022d96102ad300016d99c024c35601b0e6607e0e65017c23b09d29df0f8d41b10493de1030000433109123947c704100bc6e301282c5400a001c0169a44151164c3255848197582c15d16200af162c127163c104161c0f2002405000010e542248e502bc0bc6e301282c5400a001c0169a44151164c28b58680dd582c1960001089162c008049c0bc6e301282c5400a001c0169a44151164c33259281d8582c15e0001089163c00804100bc6e301282c5400a001c0169a44151164c3215838160582c0f60001089161c00803c812a5828128163000b6e340bc164435a2c5400a164c00e16141269a44014001c20642740af002405000010e542248e5163858a162058602bc1272c3c2a82c342a72c2c2a62c241ec2c1c37f0001b8d2c500bc002c58d0d3458504985910d685930038007005a691020c7c6023000901406ad07411fe0170d4a074a7ab08f08e300f435601b0e6607e0e65017de1c01829df0f8c000439509d42248e5163858a162058602bc0ee615c16977640541ee000f46ec08c1f1415b1f041531a9432704700001a8c3ab42603cf047c10446d80b830bc273001801430b40d130a40b630840b5775011b9a4016f74083a8614c04f47cc252478c143469c0a746ac0d346cc0531efc0311f0c07a1ef4079784426d780414f77140ec77240d87744080613c070621c09008e000308dc04e398c0ac1eec0ae04840054b0407b65740c14b1408b65840ab4b3405a65a40924b4004665b00734b5005165c00c34bf409c66640f44c0005b66700934c1406866841504c3424166a42714c6004766d00121f2415c08f403035241f6770436147f805c35281d2238c03d0d5806c39981f8399405f7870060048c019468c21f5c943661abc0029eac23c1f2c2f108ec274a77c3e350cc3f550984155078413506c41250584114fbc40f4fac2f04f9840e4f7840c4f6840b000109d42248e51f186ac02302581efc0311f0c07a1ef40791f1c088626811e613c070621c09060fc18d08e000308dc26e1eec0ae4af416a65640f24b3405a65a40924c1406866841504c6004766d00121f2415c08f40300d5806c39981f8399405f08ec274a77c3e350cc3f550784134f9840e4f5840a0001e1c42248e5018005000010e5002405007e0e6701b0e65017c8e40564357014108802e960b034109c012161f022858f02bc58b02185890214587018166702f29df0f8c000439400901402581efc0451eec0441f0c0431ef40381f1c0dc626805862080266158018614801d08f000308dc3531f2421e08e402a352c05c787036e4af00067b6804a6564028468c15f47fc02323881594c6400c4c4407d4c040074b540094b44004399801b7bbc02e7bcc0417c7c0427cbc1ca66d40827cdc01e0d480690d5c050161c0601624085162c086163c0af4270048587c08a42200ba582c0d0599c0bc08ec2744f5840aa31419150cc3f550ac416506c4124fbc40f4fac2f000010e5239000905641a60d401c35cf002b0488000047c339047401a048400530c400d5c943661abc0021ab41d39eac152399430947fc02366d408246ec01c65c403c0d480690d5c050161c0601624085162c086163c0af4270048587c08a42200ba582c0d0599c0bc4fbc40f50cc3f5a77c3e300011a343948e3002415f0bb9dc10d84e6502352fc00912cc00212c0005d1a3069d2bc0019f1a036deea0179ede0301eda012999907a5969079195d05b5959033c8de00b08db057c8d305652c400a5ee207219610a6c8d501908d9019596d00ec8d7019997100f08dd019d99d01d27ab05492d10011eef00b92d50025ef301052d903a5ef70855301001df1f01093090085f2701d531101f5f2f07293150359f33085d3190031f37007835201a435701405870180589021458b021858f02bd09c012161f022908802e960b034166702f0e66006d41610453e610393da102d3d610288e101648e710213de10328c506454330fd542f105d42b1059423105141b10493f310413ef103d3eb0bc000043948e4,
0x12c1c0e31a801626fa006e5ce01160008001047000000141a8163418a161435d047c19b43241a3469c0a7423409942440ca426406261fc18f77140ec610c14c611c14d613c07008e000308dc0a9614c0321f180b608f40304b0407b65740c14b1408b65840ab4b3405a65a40924b4004665b00734b5005165c00c34bf409c66640f435281d2238c03d0d5806c39981f8399405f164c00e164435a00240509a44014001c02d1ab40c51a8c3ab1aa42e60484005048c019468c21f5c9419e1abc0029eac23c42240af16240c600011e246dd1b246a90e542708e51a900b6000c23903b023702a5dc4029d85300c91a606707c602d909d02d423d00c12c101ed95d03052d0011996c01ccd4a07488e300f435601b0e6607e0e65017e691005000700b46ad031412300651a3087d72506786af000a7ab08f108902bc00047891b746c91aa43948e51a9058903183b630b40c730a40c630840c500027aa1ab4122031422330bc17b1a8016272e820b5ce01160470000047c19b1abc0021a8c3ab1aa42e6048400500027aa9a411e246dd1b246a91a642706ac1a90589048819c0040c2f05ecc2d0420c290418c210935cba045d7390588c2b05f8c270294c2504f4c2307c46a1025dce702f9cb701a9caf0239cab045172908286af0008c3100340009ea91e246dd1b246a91a642706ac1aa06a41a8811f066c0131aac19c1a9c19b1a7c16200017391ab86ac1aa06a41a886a0058829b2384059000196123908e223708d823588d4016431023840590001edb65a48e2064401ba3141910000e66239001b06508e101640009a40e623520c2e1f186ac065006ca77c3e30000e67239435601b005fa77c3e30000e65239405f02b29df0f8c000398c8e502b0309a77c3e30000e65238c35606cc308a77c3e30000e63238c1a907368c5064400035247c90690307a3141910000d491f1c23c0654306a3141910000d451f1c1900c168c5064400035047c7061c304a3141910000d3f1f1c1860c0e8c5064400034f47c7061001250cc3f500019b40d5c01200794330fd40007cdc353007808250cc3f500019b50d4c082085d42f105c0007ccc35305e01ca50ac4160001f2f0d4c1771019426105400066a035105bc405508c41400019a40d5c16a01d542310500007c9c35301d4150507841300019a10d5c150025141e104c0007c899a00d4c094048941e104c0007c883510488216507841300019a00d4415f024d41b10480006670357024c042506c4120001f1f0d4c04201d141b1048000667435301d01c9506c4120001f1f667435105640f4505841100019990d5c0f4036d41610440007c699980d4c0db036941610440007c683510368190505841100019980d4415108553f310400007bdc35304a80c34fbc40f00019700d5c0c301053ef103c0007bcc353010403c4fbc40f00019710d4c03c04853ef103c0007bcd9710d4412101cd3eb0bc000065b035701cc02e4fac2f00001eef0d4c02e00ed3eb0bc000065b435300ec0f34fac2f00001eef65b435103cc0924f9840e00019690d5c09201793e610380007ba99680d4c05e02053e610380007ba835102041204f9840e00019680d4412002ad3de1030000658435702ac1c84f7840c0001ee26580353047c0c24f7840c0001ee20d440c2047d3de1030000658035103c40c14f6840b000195d0d5c0c103013da102c0007b7995c0d4c0c002453da102c0007b7835102440d94f6840b000195c0d440d901293d610280007b699580d4c04a03c53d610280007b6835103440354f5840a00019580d44035012cd4d0bc80003528d483518d443508d4034f8d3c34e804b00b08e710208e1016400023908e223788dc23688d823588d4234802c003c7cb0bc40001f207c61f107c21f007be1ef07ba1ee000f007c355100c0000d583520d4001f000c23b09d000008f023808d8003004c6ab06706a7066c69f05886a501306a1025d738045d735051d729082811e000011d082dcbb05ecc2e06506ad07406a90b986a30ead1fe0170d490eb11b602e1e1c0479dd4046d89b0961853013d1e3050d1a7029d1ab034d1b3014c7bf00c47c301e87bd01e5e01053ddc503b1dc90361dd1020184f01c18870240238000c2370138e6302b07bb02b812100152c101ed95d03052c5022d96102ad2cd016996902492d0011996c01cd2fd027199903d1300016d99c024d30501a19a10541318011d9b400487c9057023d00c0d4a07488e300f435601b0e6607e0e65017e691005000700b412300651a3087d72506786af000a7ab08f108902bc8e1016423b09d29df0f8d4330fd541e104d41b104941610453eb0bc13e610393de10313da102c000439509c23947c602d80131a8428e1aac0371a9c0361a7c03e5cc43de1a943275e0020e0470000047c08e30b40d130a40b630840b572c839372b8105740818430b81941ab41d01aa42e61a8c3ab47f805c46d80b8787011e775011b626c258614c04f47cc252478c143,
0x1016996902492d0011996c01cd2d40145970030d300016d99c024d30501a19a10541318011d9b400487c9057023d00c0d4a07488e300f435601b0e6607e0e65017c5930038b1500285910d680090142691005000700b46ad031412300651a3087d72506786af000a7ab08f108902bc00046dd0e523946a402d801030b410a30a4109308c21d30842f872f807f1a801565cf40c71a7c1571a8c12c30bc1b4309439a5db42e873bc18b47ac14478241c7621809a4340213162c33d42640fa30ac17e739c0be478c0c6309c0a52c2c24472dc06a6e5425c0478000001000116240b5163434d0474164000c2af42440ca427003247980e7433006346e8054428004d611c2ea1f1804e781021162080bf776014e61580ed61480a908d800308e40d877200d346a80b600240501eec0ae048400530c400d4b0407b65740c14b1408b65840ab4b4004665b00734b5005165c00c34bf409c66640f44c0005b66700934c1406866841504c6004766d00121f2415c08f403035281d2238c03d0d5806c39981f8399405f2c5400a9a44014001c02d1ab40c5048c019468c21f5c9419e1abc0029eac23c42240af00011b746c90e523946a402d82dc593c3336f441ee161000b2c302d9161c33b2c4c2452c443862c3c2ad2c1c38542340996e7025d610c1c4586c1b577100a7163c1d5162c22446983aa1a801561a8c1661a7c15730bc0a6164c00e164435a9a440140478000048400504741641abc0021ab40c500027aa72d92c0479d1bb46dd0cd4285099352cb0a1f1c6a4163058808dc122002000600140fa0040c250e54c2d0428c2b05f4c290425ce60f99cbe01fcc230874c210be17650d3173d05546a005586a3059869f055cc2f02990980310b110921bcd097c58f0d490c9068d87f0fe9e00050cc31003411e0000121001411d05906af00086ad0314c2702940009ea9cb64bf11e7478d1bb46dd0cd428509d352cb0a1f1c6a4163058808dc122002000600140c60044b13091cb0f0918b0904edba40448b0703116230660584002c5870770b0d06a9b9d06e858b0cf45930038b1500285910d6a691005000043350a14260b102c2858e1630588002000600140c40511e09071d1ea062d8860269cee06d10d0084c58b0cf50990298c2e0040c2d0428c2b05f4c290424c230394c2106c8c270294c2504f5cbe01fdcb701a9caf0238004000411e000058d0d340030abc11d046109c00c90cc018d1ba01510a001347c6013988202fddd8053985603b585202a4236000c239053de00050d1e202d973d031c6a30eac00901407bb02b81210014c3100352d0011996c01cd2d40145970030d2fd027199903d1300016d99c024d30501a19a10541318011d9b400487c9057023d00c0d4a07488e300f435601b0e6607e0e65017cb15002a691005000700b46ad031412300651a3087d72506786af000a7ab08f108902bc00046dd1b246a90e523946a402d8001000c2af00141a8161435d42340994330063432413e42640a64244105610c1c41f1804e62080bf30b801008d800330b410a30a4109308c0e530841b230ac17e309c0a5309413d08e40ec72f807f739c0be72dc06a72bc08e77100a7047800046980fa0474118428015a46e8054776018a163434d42700b616240c61eec0ae30c400d4b0407b65740c14b4004665b00734c0005b66700934c6004766d00121f2415c08f403035281d2238c03d0d5806c39981f8399405f164c00e2c5400a164435a00240509a44014001c02d5cf40c71ab40c51a8c3ab0484005048c019468c21f5c9419e1abc0029eac23c42240af00011e246dd1b246a90e523946a402d800f1f141a11f041a01ee41691f0c07a1ef40791f1c1161efc03161580ee61fc18f610c14c611c14d613c070621c09008e000308dc14e1eec0ae4b0407b65740c14b1408b65840ab4b3405a65a40924b5005165c00c34bf409c66640f44c1406866841501f2415c08f40300d5806c39981f8399405f001c02d42240af0001dd8439509d239458806282262c4c03f2c3c0526fa006e2c1c1920008001162800b00141a8161c33b16142db163c1da428004d43241a3423409942440ca4264062434409a164c00e164435a9a44014163434d0024050000188661f9857613984661090e542747c7162000604582262c4c03f2c3c0526fa006e2c1c1920008001162800b00141a8163c352161c33b16142db432413e42640a64244105423413c30b8010309c0a5308c1f130b410830ac10730a410630941b0308424d739c0be72dc06a72bc08e72ac11472e811704780005ce41620474118428015a1a843aa30c400d164c00e164435a9a440145cf40c71ab40c51a8c3ab1aa42e60484005048c019468c21f5c9419e1abc0029eac23c16240c6163434d001c02d42240af002405042700b600011e246ed1b746c91aa46990e523946a403e81551a7c0fa000173d1ab86ac1a906a2031c0ee615c04d7764054428422646ec3aa2c4c03f2c3c052,
0x10474261048400530c400d00027aa5cd11e646e91b646cd09d04880b6098411c000173508c411f0b946a2031c12100146af00086ad03140009ea973d46e91b31a9012202d42130010001162c33d000c2af42640de4344294433019d428012b5cd405d1ab01c35da006f5cf002b2c5400a1abc0029eac02739941b346dc01565b403b46ec01c65c403c479c02066740740d4412247a809d66800940d48069163434d001c016002405000026907c891b3439509d238c356048c0b200b08df05c88db05c48d305c08d504088dd08888d708808d9088596c01cd95d0304e590f10e5f0f180007c88e5a23908e20d5c0af04585890cf185606890910329887024187f063d84f01c10a005698470535843053109c066d3050b292fd0f012cd0b1d73d031d2c50b152c10b1011e0001f2309506a90b99f1b0efc6a50ed5eeb0b186a30eadee30eededf0b0c11d05906ad03151eb0a951e308f51b306951ab07851a708ed1e607ad1ba07991b607941230750e6400f48e200b08dd04e48d904e08d705b88d504088df0c388db0c348d30c319a1054199c024d99903d1970030d96c01cd969024996102ad95d030435601a43530078e610b34e5d0b30e550b2df36003131801ac0090140e66006c8e502a589a02c8007005812100146af000a7ab009e691020c00043947c708e403d0040c2f05ecc2d0420c2b041cc290419cba082c11c000011f051d1b602e11b3014ddd4046ddd10200238000c23702a585300c909d02d47c602fcc270494c250490c23048cc21056173401306a402d86ad03141230065725067908902bcd4a0749318011d30501a1300016d2d401452d001192cd01688e300f423d00c19b400499a1054199c024d970030d96c01cd969024835601b0c3100346af00081210014e6607e07bb02b91a3087e7ab08f0e65017c00043948e502a400f1ee429c1f1415b1f0415362081c647f805c047000078140e7787011e047c147479c3b5626c25846cc0531efc0311f0c07a1ef40797744080613c070621c09008e000308dc04e1f2415c5cd004c1a8c0b05cb434500013194c113014b552d14b30d4b1f187ba1ab86ac1a9423c048812002fc01030bc1b430ac2b373bc18b47ac14478241c7621809a4340213162c33d30b439d30a439c426406273c83ea613c1c5047800077400530010001047416446c83b5000c2af47b83b447980e746d80b8433006378303fb7810211775026a62080bf08d800308e40e342800c6048400530c400d08f40304b3405a65a40924b4004665b00734b5005165c00c34c0005b66700934c1406866841504c2037b669016a2c5400a9a440141ab40c55cd004c5dc43503084158308c1233094124309c125048c019468c21f5c9419e1abc0021a900b6163434d001c02d42240af002405046e805435281d29eac23c238c03d0d5806c39981f8399405f776018a16240b500010e542748e51f1c0b5045987f063d8430531847053584f01c188702412c101ed95d03052c5022d96102ad2fd027199903d130501a19a1054000700b585606890a003181210014c31003423d00c12cd016996902492d40145970030d7340130c210560c23048cc250490c27049412300651a3087d72506786af000908902bc6a402d91ba0150d4a074a7ab08f08e300f435601b0e6607e0e65017ddd8062858902d4000439509d23947c708e40e30040c2f042cc2d0428c2b05f4c290425cbe098811c000011f051d1b3014ddd10200238000c23703b585701340005cd52d54b311bb4280d4b30c0c263090c2230807c708f012204800c607b8b0c0045bd00b68b0909d50cc018c586002d882071858b113de05039cc2f042d1e70835cbe098811c000011f06f976908cd72c02c0b1102d0b0b04e8b1300fcb0f0148b07038c6a2031dba00445be801b973c056800200050a1068800506a11ba015185704585850b6c58f0769dd8062858902d458d0d350c9068d08d0265091032909901890d1026909c00c87c6013d1ab034d1b3014c7bf00c47c301e87bd01e5852046d87f063d8430531dc903618470535dd1020184f01c18870240238000c23709a9dd502e11b702d87bb02b812100152c101ed95d03052c5022d96102ad2cd016996902492d0011996c01cd2fd027199903d1300016d99c024d30501a19a105407c9057023d00c0d4a07488e300f435601b0e6607e0e65017c5930038b1500285910d680090142691005000700b46ad031412300651a3087d72506786af000a7ab08f108902bc00043948e51a900b6002c5870cec5850b6d08d02658430711dc4029c58f07551a60ea86a0055869f055c6a304b0c2f06d176d0ba1cef062d1eb0511e09071d88602690d0084c11e0000004000458b0cf458902d458d0d3411d05900030abd099018909c00c91e6039d0cc018d1ba01510a0013584f07147c60139e04084588202fddd8053985603b585202a4236000c2390201dd0014d1b202d87bb02b812100152c101ed95d03052cd,
0x15ce019a1a900b55cd00b6048c10146c803365a0083479c02046ec01c46dc015667407465c403c65b403b0d480690d5c1034270206422002d30bc273001801404840051abc00230c400d9eac02f000269143948e31ab00830698350070d1a2006573c00ad7250d986af000a7ab00bce6506cd1bb007197100f035201a400043948e31ab0356048c101070d73c00ac122000011f0ce411d00691a200a19580129edb00192bd09e435104817250d98d490860e6506cd1bb007197100f11ff008d9b50208d3b0d9c7c9057023d03c87c7020d1b7005596d00ed2d10011eef00b92d50025ef30105301001df1f01093190030e66006c8e502a5f37007835201a4357040c12100146af0008c3100367ab00bd08800b400600500009a4596843948e31ab008309607bf01147bb01107c904047c3010c7bd00e189a01618820099856006185200740004c613004b512d046d87c608f40f20b64b1305e4b1102d0b0f06adba003a8b0b086cb0709d961f0210588031058f0460b0d06a9b9d06e8004000458b0cf40030abd0cc018d0a0013509901887c6003c7bf01147bb01107c3010c7bd00e07c50a087c10a047b90a0184f008988200998560061852007423c000c2370d4c7c9087823900a8d4b0170d470aecd430ae8d3b0ee9e1c0db92bc0019eda0128123006595900a11a307057250d986ad03c92cc0021eea017996900cc58d0d351b302c85910d68b1500285930038007005800901406af000a7ab00bd2d10011eef00b92d50025ef30105301001df1f010931101f5f2f05dd1ff008d9b502093190030e66006c8e502a5f37007909c038c35201a40009a41f2243948e30d580b205e4b120045ba003a8b110bd8b0f0bd4b0b0bd0b0909dcb070bcd61f0254b1500280009a4109d2c3058f002000504600c42c2c13a2c4417a6e800ea6e90112587c161588c198161000b161c118163434d42700e3428004d61580184b540097bcc041162c33d4264062613c0224b300087ba805e65a40330024050433006362080264c04007399801b23940a97c7c04200011b243948e31f1c6ac164859016385880d4c23d048800600140c40040c2d0e48c290e44c210e40c2b05fcc2505f0c2f06c4c2306bcc270295caa0981ceb0465cbf0525cbb0521cb701a811e000011d0b85729042973903e91aa02cd960047dee300a52c500e984603291a6026d090097195c0301b940911edf005cb0a03112c100d0b1105e98420265ba4044908c0ced62301d812100146af0008c3100367ab00bd1b7005596d00ed1bb007197100f11e7008199d01d058d0d3509c038c0090141099018984f00892cc0021eea017996900cd0a0013585600612d50025ef301050cc018d8820099301001ce66006c8e502a5f1f010800046c90e5238c7c71ab058e16205870d4c23d04880060014118004c6ab0d0c6a90d086a70d046a30cfc69f0cf86a10d286a506680005ce17291ab86ac04281621a843441a943405cb03dc5ca02e10470000047c20c1aa40f91a8c06104840051abc00200027aa5ce51b646ad1a71ab012203e800b1614126162c127161c0f2422028d5c90019468c1a77b680b94af00fa1f1c109163c1da16241d904880c543442949eac02f4c6400c7cdc01e4c142ca47a809d6680094164c00e164435a163434d42700e30024050001c0164b30008399801b23940a97ba805e65a403300026907c891b243948e31ab435303c80b7774018e352834e08d800308f42eb08e403d4b30008399801b23940a97ba805e65a403342603495cd02e404880c59eac02f00011b243948e31f1c6ad0d4c109003c7c50a207c10a1c7b90894d4b05107c304d87bf04d47bd04d07bb04cde0909b189b01ac238000c23703b47c9057023d039c12203140009ea93184c112cd4af11eb46c87c61ab40fa0a18d4b02dc7be0ce87c30d787bd0d707bb0d6ddd0063984e083c0009ea92cd46c87c81f186ad08dc0ed05a07c303f87bf03847bd03807bb037c7c902b583e07080004af07c608f4123039c05504880c55ce41631ab01c146880e39a44014001c20600240509eac02f46dc01565b403b00010e542708e30d4c0e309607bf01147bb01107c700c87c3010c7bd00e189a016188200998560061852007423c000c2370d4c7c9087823900a8d4b0171e1c0db92bc0019eda012995900a12d10011eef00b92d50025ef30105301001df1f010931101f5f2f05dd1ff008d9b502093190030e66006c8e502a5f37007800046890e542708e30d4c0e3000011d0b9c11f083176d0a4573806686a402d573402d812302c812100167ab009d1b7005596d00ed1bb007197100f11e7008199d01d11ea02759a0025035201a40009a41f2246cd0e542748e30d580b20a586a30d2d73d02d46af00086ad031469f076c6a108c06a908c80009ea973546e91b31a9012202d401030b41f330a41f230842b130ac17f309417c30bc1b1309c1f4308c1af72d81bf73ac11972fc14972ec1480478000,
0x10db93190031f37007931101f5f2f05dd2d10011eef00b823701592bc0018e66006c8e502a5dc10d848e30058e6502351a3069e7ab054835201a435701cd96d00f5eda01ac00043948d3020c0112c440b42c4c03f2c3c0526e801116fa006e2c341932c2c1cc2c2421c2c1c1920008001162800b00141a8163c352162433c161c33b16142db432413e4244105423413c163434d42640a6428015a739c0be72bc08e72ac114427019b72dc06a5cf40c704780001aa42e61a8c3ab1a943b5047416430b8194478c132469c0ff46ac10046cc0b1479807846e807735241a41f2025846d80f2398c1b90484005048c0195c943661abc0021ab406362682be611c03a613c0221ef40381f0c043614801d1eec04461580181efc0456208026610c03461fc05708f000308e402a787036e08dc056164c00e2c5400a164435a00240509a44014001c02d42242ee4af00064b000177b780c0657416b4b100297b8811f65840592354064235c06665c403c2364065237406766740744c6400c7cdc01e4c040077c7c0427704361399408d468c1a79eac1524b640e97bdc12a4b440047bbc02e4c540d67ccc1784c4407d7cbc1774c240217c9c0754b540097bcc0414b300087ba805e65a4191238c0167b6806b4bf0024399801b23940a97c680db0d480690d5c07365b403d66641e700010e5234c7c6020c1cf4af40b9399801b23940a9238c0160d480690d5c07365b403d0001eda439406b0748d4b0170e650235e1c0db91a3069d2bc00188e300592d10011eef00b931101f5f2f05dd3190030e66006c8e502a5f37007835201a435701cd96d00f51ff07427ab009e69103d40007b6d0e51ab406300b08d904e08d50409969024995d030435601a435300ec8df05c88dd04e48db05c48d70de48d305c08e502a48e3005800065b50e500f402c237c176236c175234c1742374067235c066236406523540646680094667407465c403c65b403b0d480690d5c0af23940a9238c0160001f224394e5a00bc1fb78202ed352834e08d800308f42e008e403d1f1808347ac2944340213162c33d42640de5cd405d46c806b0010001000c2af433019d428012b5da006f163434d4c6400c4c04007479c0204b5400946ec01c4b4400446dc0154c1002542700e37cdc01e7c7c04266740747bcc04165c403c7bbc02e65b403b7c880b20d480690d5c1d42c5400a001c01604880c59a440f51ab00631abc0029eac02f0024050399801b23940a900010e5238c01609787c304d87bf04d47bd04d07bb04cd88603c189b0afc238000cd410ea4d3d0e90d490ae42370bb4d450eccd3f0ec5dd502e1dd0014de0907ecd4a020c7c9057023d03c91eb0a500009ea93184c153004b512d046d91b343447c61ab4083003c7c50a207c10a1c7b908947c30c747bf0a187bd0c707bb0c6c0009ea8d4a1f207c61ab4083012cd4b02dcd470ae0d430adddd0023de0803c184f0ce98870978d490438d4507fcd4107f8d3f07f4d3d07f07c304d87bf04d47bd04d07bb04cde1d00a989b01ac238000c23703b4d3b0d9c7c905712cc002023d03c9eea01787c7042596900cd3040095f2202ca69103d51b7005596d00ed2d10011eef00b92d50025ef30105301001df1f01093190030e66006c8e502a5f37007835201a4357075012203167ab00bc6ac018c00046c90e5238c06b0044b1102d0b1300fcb0f0149ba00445be801b8b0d064cb0b0730b090870b070648002000458a002c00506a05870cec5850b6c58f0768589076509902990c904f9091041508d04f10d106d0c2e004058d0d34c270294c230394c2d0420c2b041cc290418c2506c0c210935cef062dce702f9caf0239cab045109c066dcb701a90a00569cbe01fdcba045c11e000173d031d739058811d05906a90b986a50ed46a30eac6a10ea91eb0a951e607ad1e308f51b607951b306951ab07851a708ed9a1054199c024d99903d196c01cd969024996102ad95d030435601a435300f197000711ba018c12300651a307045910d68b1500285930038007005a691020d7250d98009014012100146af0008c3100367ab00bc00043948e31ab00630040c2f06c4c2d07ccc2b0ac8c2907c9cbb0f89cb60b8c11c000011f0830c270494c250490c23048cc21056173806686a402d573402d91b20310004000458f076858907640030abd0d102690cc018d0a0013588704707c603c98820099856006023c0e087c90878d4b0171e1c0db92bc001931900311ff008d31101f5301001d1e700812d500252d100111b700553040095eda012909c038df3700799b50209f2f05ddf1f010999d01d1ef30105eef00b996d00edf2202c835201a4357030d9710798e66006c8e502a41210014c31003400700585930038b1500285910d6995900a012300657250d986af00091a3070400901427ab00be691020c00046e90e5238c6ac018c01030b41f330ac2b230a41f272d82e30470000047c20c309c1253094124308c1233084158,
0x165b403b0d4801f0d5c0af0d441220001f2239688e423880630178352007d96900cc357040cc3100346af000812100140007ba91b242248e31ab035001480112c4c1792c3c1ab2c1c2ae6e800ea2c441ae2c341ad2c2c1ef2c241ac587c08a6fa41bd599c0bb2c5400a4394016000109d001405000f4000427400300fc0112c341ad2c241ac6fa42df2c4c1792c440b42c3c1ab2c2c13a2c1c2ae599808a6e80111587811043940162c5400a000109d000c03d00367ab009c00030c400d000a7ab009c0001abc00200167ab009c000048400502f0b1500280006e3402f009e69100500009eac027002a69100500002c5400a003a6910050000164c00e005000700b40009a4401403ad0e50058000001c02d076458804590d1026909c00c87c600fc00700b587f015d0890bb984300d12fc00912c0005df1a036dede030199907a595d05b48de00b08db02c88d3020d84f008984700e988704718560061852007423c000c2370159dc10d8423900a92cc0020e650235e1c0db9eea01791a3069d2bc001996906467ab0549eda01ad2c400a5ee2047d30400959610165f2200bd3190031315035931101f53090085301001c8dd019d2d903a52d500248d701992d10010e5b080df370079f3305e1f2f05ddf2701d5f1f010999d01d1ef704a9ef3010597100f1eef00b835201a435701cc8d901948d5019196d00f48e30058e66006c8e502a4009014000043940160044b1102d0b1300fcb0f0149ba00445be801b8b0d064cb0b0730b090870b070648002000458a002c00506a058f0d485890cf05870cec5850b6d0c904f9091041508d04f058d0d3509902990a00569ce702f9caf0239cab045109c066dcb701a973d031c11e00006a90b986a30eac6a50ed411d0590c2e06511e304c91a703fd1ab04011b302c51e601e11ba01dcd4906907c809611b603c8e6306e4121001412300657250d986af00086ad018d89a0af984700e984f00887bd00e07c3010d85200747bb011185600607bf0115882009984300d187f015c23c000c23900a9e1c0db823701585930038b1500285910d680090142691005000700b50890bb92bc00192c0005dede030195d05b52c400a5ee2047d96101653190031f370079301001df1f0109dc10d84e6502351a3069e7ab05492d903a5ef704a92d10011eef00b93150359f3305e131101f5f2f05dd3090085f2701d52d50025ef301052cc0021eea01799690645eda01ad2fc0090e66006df1a036d99907a48de00b08d501908d7019997100f08e502a48dd019d99d01d035201a435701cc8d3020c8e300588d9019596d00f48db02c800043947c600fc0112c440b42c4c03f2c3c0526e801116fa006e2c341932c2c1cc2c2421c2c1c1920008001162800b00141a8163c352162433c161c33b16142db432413e4244105423413c163434d42640a6428015a739c0be72bc08e72ac114427019b72dc06a5cf40c704780001aa42e61a8c3ab1a943b5047416430b8194478c132469c0ff46ac10046cc0b1479807846e807735241a41f2025846d80f21f1c0b2164435a2c5400a164c00e9a44014001c02d61fc05742242ee610c0344bf00244b000177c680db7b780c066641e8657416c00240504b640e97bdc12a4c240217c9c0754c540d67ccc178398c1b90484005048c0195c943661abc0021ab406362682be611c03a4b100297b8811f65840592354064235c06665c403c236406523740676674074613c0224b300087ba805e65a41911ef40381f0c043614801d1eec04461580184b540097bcc0411efc04562080264c040077c7c04208f000308e402a787036e4c6400c7cdc01e4c4407d7cbc1774b440047bbc02e08dc0564af0006399801b23940a97704361238c016399408d468c1a79eac1520d480690d5c07365b403d7b6806b00010e5236c0b2076458804590d1026909c00c800901418520075856006188704713040095f2200bce5b080d84700e984f008984300d187f015c23c000c23900a9e1c0db8237015800700b50890bb92bc00192c0005dede030195d05b12c400a5ee2047d96101648d501908d7019997100f08d901948dd019d99d01d13190031f370079301001df1f0109dc10d84e6502351a3069e7ab05492d903a5ef704a92d10011eef00b93150359f3305e131101f5f2f05dd3090085f2701d52d50025ef301052cc0021eea017996906448e30059eda01ad2fc0090e66006c8e502a5f1a036c35201a435701cd96d00f599907a000043948db1f1c0b2076458804590d1026909c00c87c6020c00700b587f015d0890bb984300d12fc00912c0005df1a036dede0301999079d95d05ac00901412d903a5ef704a9301001df1f01093090085f2701d53150359f3305e1852007585600612d50025ef3010588704713040095f2200bce5b080d84700e92c400a5ee2047d96101648d501908d7019997100f08d901948dd019d99d01d184f00892cc0021eea0179969064423c000c23900a9e1c,
0x11ab41d3399801b9eac0271abc00243940160001089352c7c7162c23c002405200b08d908848d50a0c8df0c388db0c348d30c308dd08888d70880356007c35301ace610f1ce5d0f14e550f0df22018c35102040007ba8e5e3968e5839588e4238806300b08df07908db078c8d307888dd019c8d701988d901948d50191968017999d01d197100f196d00ec0007ba88e4238835301ac01030b40a430a40a330840a230bc1f530ac17f309417c309c1f4308c1af729803973ac11972fc14972ec1480478000047401a4688185048c12b7700056479c02046ec01c46dc0154af0069667407465c403c65b403b0d4801f0d5c1035c9436630c400d04840051abc002399801b000183f43350a04224d4b238c6ac0d40237018801030b40a430a40a330840a230bc1f530ac17f309417c309c1f4308c1af729803973ac11972fc14972ec1480478000047401a048c12b468802846ec1bc46dc1f0479c0202388059667415965800f165600350d4001f23942bd0d5c01223740a123640a0235c09f235409e66d410f0d4c0427b680b97c780074af018d4c0026b30c400d04840051abc002399801b000188360fd72443350a0352c239014803f621c235620829d6138062611c355610809960f8088434420943301134284208426018842442d3423025a42200ba5948199593c22c5888229586c1d75848197583c28a582c15d162000b162c228161c22716440c81634096161406d587c2d608f40dc59980d70020001163c06e0014050000c03d6148234626c137399801b164c00e4394016001c02d000109d352c7c700fc05f39901f8239001b0000e66006c07d048c12b469809b46ec1bc479c02046dc01546c803346a80b32388059667415965b40f365a012065800f165700d90d4001f23942bd0d5c01223740a123640a0235c09f235409e66d410f0d4c02e7b680b97c780077bb80044af018d4c0026b4b4021008e000308dc03f1abc002000189a6219883614d84f611984360fd0a04275089399cd4b08f003f00499b5011c35601b08e4018c8e300fc3510488e5b0811ee300a5f230095f370b392c50fbd30503bd31904740006269886613d846610d09d4224e67352c23700fc1f77710267469c08346c80b746a80b34b00017479c02046ec01c46dc015774018e658011f7b7806b667407465c403c65b403b4b3000839941b30d4801f7ba80520d5c1031ab41d30020001000c03f001405030c400d1abc0020484005001c02d9eac0270001ee2613d8434275089399cd4b238c35008dc03f000c2370ff8239063530c06e12bd02e5f2a0f21edb06dce5a01b8e66006d88f0dad88708d48e5041187f0d8984e01898460329842026583e02210d90f650d108250cd0b750c90f4909806210900b4908c096908802e965a0cd965208b564e0cd164a076161b0cad6130c9160f0c8160b057985208d0d4a0d3823d0370008000400300fc005014000700b400042747c7163c06e007c3510480357004996906459b5043deda02e52bc0634238000c23703bd3040095f22018c8e3022835300b9eee00112d001b8e66006c000621987e614d84f611d84360fd09d4224e5a352c8e408f006e001df1f056530002a999c0081e0403551e602291bb06f0238000c2370fe11ff008d1b700552fc00911b200cd1aa02cd1a6026d9b5043d96d03cdf1a0369968048196003c595c0365eda0344350007c357040c6ad074c008000400300fc005014035300b8c3100346af0008121001400700b67ab009c0007bbd87e4275089399cd4b238c23c02280131a940981a840871aa40f91a8c0611aac0371a9c0361a7c03e5da006f5cf002b5ce00555e00049048807d1ab41d30020001000c03f00140501abc002001c02d9eac02700011fe47991ba46d91b346ad1a7427408a007197100f11ba020d1aa093ddc809a52c400a5ee201b91a607dddc4099d2c0005dede01ad1b202dddd006392cc0021eea01491e7008199d01d0e6506cc352007c357040c8e2018c35104891b701f1f230095dd50fd130503bc236000c23908406ad074c008000400300fc0050140e66006cc3100346af0008121001400700b67ab009c0006219853613d847610d2d042750893968d4b239023c01b81c35cf002b048807d1ab41d30020001000c03f00140501abc002001c02d9eac02700011e646e91b646cd1ab469d09d39908e30d4008306686a402d573903e973402d86ad074c008000400300fc00501427ab009c00700b400047991ba46d91b346ad1a7427412201f40d346a80b377242ea658011f4b142c50001ee2611ce67352c8e30d4c23701b80a7469809b77141c465700c04b042c40001ede610ce67352c8e30d4c23701ac028468c0e6656004a77042647b6c006000183f4af0e67352c8e30d4c23701a405377441c546c80524b342c70001eea613d089399cd4b238c6ac0d40237014802c237c176236c175234c1742374067235c066236406523540646680094667407465c403c,
0x1016023c0d38d4b00c989b04dc6af0008e66006c1210014c3100350e500580001f1c03202ed6660340004000560a04a000309650e5005800700b5b8d00bc000422400800bc0320000d4b1f1c03202ed6660340004000560a04a0003096508800fc009037023c00c9b8d00bc00700b50e50058000352c7c700c8028238806465600350d4001f0d5c01266d410f7b680b9468c0e64af01c277040d260fc12e35201290d4c01e7cd800c4c60058626c13708f0032399801b43940160001088352c7c700fc00b161c0f6163c09516440c81634096161406d162c22a162422958280ba587804859980d7588c208002006142800324224052427403f164c00e43940160000d4b1f1c23c00c800a00010a100200610029be90b7dba406ec002000400502ed666019d622018400700b50e5005800042840080028198162c0861624085161c076163c0f7164c00e0001666588c0670029ba40449be906f40040004003081d0e5005800700b400058890a100200610318c270494c250490c23048cc21056173401306a4031c6a30ead73c05691ab034d1b602e11b3014d1ba0151dc90361dd4046ddd10201dd803b8238000c6ad0314237047412300652c5022d2d001192cd01692d40145318011d1a3087c8e40189970030d96c01cd969024996102ac356007c35302099b400b1edb019835101908e30185857013589b04dd85300c909d00fd72506790890148c31003412100167ab009c6af00090e500580004280d4b1f1c23c00c802c237c0cf236c0ce234c0cd656004a0d4801f239406c0d5c01223740a123640a0235c09f235409e0d44064399801b0001eda66d08e200b01454c6400c4c240214c040074b540094b440047cdc01e7c9c0757c7c0427bcc0417bbc02e0d4801f0d5c0124af000666d410f9eac027399801b0001edb42810880d4023c019819165a01207b680d100008e20d44064004c6a507786a304b06a905946a1021c6ad077c6ab00dc6a700d869f00f9775098d76d046973c00ad780012412200011ff008c11f00e411d00691f209011ea02751bb09c99b5043d1a200a19a805bd9a0057deda034595800d43500045ca7074572506786af00090e500581210014c3100340004281088238c7c708f0061051531900313090085301001d2d500252d10011f370079f2701d5f1f0109ef30105eef00b92bc0018352007deda0044357024d99d015a7ab009ce66006c0004281088238c35008f0011031d73c05686a50ed46a30eac6ad03151ba07991b607951b306951ab07841230751970030d96c01cd969024996102ac356007d1e607ac35301d06af000a7ab009c121001400066750a0238c3500158000047c039047401a048c12b468802846ec01c46dc015656004a65c403c65b403b0d4801f479c0200d5c093729c1d15c9419e04840051abc00230c400d0001eda66710a042208e30d400110044b13091cb0f0918b070e24b0906b0b0b07bcb0d06b4b1106b8b1500280006fa1ba500280d0599c0bb582812800100010024052000c25943940166e3402f001c02d0001089352c7c708f005201592bc01a5dc11060236000d1a301542390bb11ff008d1e700812d500251bb00711b700559b5020999d01d1ef3010597100f196d00ec352007c3510184357040c8e201908e5041185606898430a610cd0b750a001f90900b4908d096d64e08ad62301d96130c8960e0580586002c58b014858f02545890210591032058d025858501b561e01206ad074d666035cd3d0610d3f0618d41061cd45064109d00fcd49065583e0220e66006cc3100346af00081210014593003a7ab009d0e500580004224d4b1f1c23c0024052001df1f056530002a999c0081e0403551e601551bb06f11b707c0238000c23709991ff008d2c0005d9b5043d1a200a1ede0245eda034595800d4e66006c00061090a1352c8e31ab035108f0061004c6a502606a1021c6a903e46a301846ab00dc6a700d869f00f976801bd73c00ad73801557800124122000011f019411d00697250d986af0008121001400047f91e646e91b6468d0a11ab00550040c2d0290c29028cc210288c2b05fcc2f0938c2505f0c2707d0c2306bdca600e5ceb0465cbf0525cbb0520c3100340005c911e646e91b6468d0a1047c06506459680481eda0344350007c35301903570188000615d84223908e208f006400b08df05b48db05b08d305ad95c0301edf005d2c10998236000c2390bb08dd019d2d500248d701988d901948d5019199d01d1ef3010597100f196d00ece66006c000615d84223908e20d4c23c019002c237c1722374139236c171234c1702364138235c16e235410265b007365a409265840ab65740c100008e42388357018801266d40470d5806c2390063238c0620d44081397c257396c2043964256395c2557bac0087cdc2ce4b3420f4c6411d08d800308e4052620829d613c299433011342842084264189593c0f8588822a58680dd626c13760f80885c94366,
0x166d40827c7c0427bcc0417bbc02e0d4801f0d5c0300d44064238c0444330113593c0f81628198162408458780484274045163c0f7161c076588807e1ab41d3002002f4220001048400543940161abc0021f1c0329a44014399801b164c00e9eac02700010a008f404402d573406fd1bb01fdcb70931cbf042cc2e004173d031cc2d0290c29028cc210288c2b060cc270608c250604c2306006a503f46a303f1ca600e5d03052d781063011e00011ff008c12300f411d00691b200cd9b5043d1a200a19680481eda034595800d43500110357040d7250d986ad074d099062561a037458a066058f03dc58701d962201f8589021161e012000800bd088000509d01167ab009cc3100346af00081210014593003800042808e308f40440110357040c8e20135eeb00212cd008984e02c51b201a811e0001cb6029811d0068c2e06511a20a54d4906907c805a07c303f87bf03847bd03807bb037d83e0708123039ce630b052bd02e43510345edb0115098062161b075c588066058b08a08e5023161f0b597250d986ad074c58701d858f03dd62201f800800bd0880004c3100346af00081210014e66006c7c700ca6910050593003a7ab009c000428109d08f4045007c35301ac35700c00007ba88e4238835008f404d031c6a50ed573c05686a30ead1e601e11ba01dd1ab04011b603c98820099856006184700e91b302c53190031301001d2d500252d100112c400a584f00887c800e1f370079f1f0109ef30105eef00b9ee2047d2cc0020352007d9610165eea018c35101908e3011412300f435700488dd02848d902808d7027c8d502799b5043ce5f0808e5b06dce590804e5708008e502306ad074c00800bd08800046af000812100167ab009c7c700c8e66006c0007b6d0a0427423d011401546d814865b40f372e81b17bb800430b80104b4001d30b40a430a40a330840a230ac183309c1823094181308c180614c04f7298039740c14b1f0c0cb1efc0311ef40c91eec089047800061fc057613c022611c03a610c034047401a1f242e24bf00244b300084b100294b0001746880287c680da7ba80817b880c27b7809165600350d4004447fc0235c943661ab41d3002002f42200014af00060d5c012048c03d66d410f399801b30c400d1f1c03204840059eac0271abc0020001edb428109d238c23d01140264c04007620c0781f200387c7c042479c0200d4801f6674056399801b00010a0238c3560d4023d01100131aac0371a9c0361a7c03e1aa41671a9404c1a8c0b01a840975e000495d9414a5cd405d5cb41155ca40bd47fc023478817346c803346a80b3469809b2388064666015165a012065800f165700d90d4001f0d4c0381f240ad1ab41d3002002f42200010d5c0121abc0029eac02700019b408f412300f403d42700440008001428400a002402d000108808f4001002c58f057858b0658589057458703d8591032058d025858501b560a02e9666035c59300390e50058000422000900b404442740500010001428400a001c02d000108808f4008000800101148e20110000428109c422023d011010f7b680b966d00234af00e747f804904880c55e041df1ab004d43940169eac0271f1c032399801b00010a042208e308f404503146ac010c6a3067c11e00006a50ed411d05511b302c51fe03311e601e11ba01dd84f008989a0160e630b011b603c98820099856006012302b4d4906912cc00213190031eda00b1301001d2d500252d100107c800e1eea01adf3700799b50209f1f0109ef30105eef00b8352007c8e501b035700c035101927ab009c12100150e500586af00087c700c8e66006c000428109c42208e208f4044031d73c01fdcbf042cc2e06506af00087c700ca691005000046ed0a03988d481ab06a41a8811f010c062239403000008e20d5c23d00c000f1efc0451eec0441f141311f0c0431f041301ef40381ee412f62080266158018614801d4c040074b540094b440047c7c0427bcc0417bbc02e1f1c032399801b00007c80d4c23d00e00f24c6400c4c040074b540094b4400446dc0157cdc01e7c7c0427bcc0417bbc02e65b403b0d4801f0d5c09366740560d4403f1f1c032399801b00010a042208e31ab023d01340131a840971a941de1aa41dd1a8c12c1aac0371a9c0361a7c03e5ca40bd5dd42635db411a5e00049048800047fc023047c039047401a47c824047a809d469809b66d410f468802866a016f668015f65700d97b680d16560035729c1d15c9419e1abc002048400530c400d0001088238c6ac0d4403f004c6a507786a304b06a905946a1021c6ab00dc6a700d869f00f86ad08bd775098d76d046973c00ad7800124122000011f00e411d00691bb00711ff008d1a200a11f209011ea027597104848e201919a805bd9a0057d95800d4350007c35700499b5043deda02e52bc070983f04b97250679ca7074508900bdef200252d40061857013435300790a10029f3600300090371318,
0x1161c076048c12b588807e161406d163409616440c859980d7002002f5c9436646dc01565b403b4b440047bbc02e46ec01c65c403c479c02066740744c040077c7c0424c240217c9c0754c6400c7cdc01e0d4801f0d440130d5c1034220011047c022164c00e399801b08f40011f240171f1c0321abc002048400530c400d439401600010a0238c6ac002c00b162c0f8161c0765938113588807e43341f5428424e30b8010163c095162408430b41f330a41f230842b1587804872d81bf42740b65cd4022048c04930ac183309c1823094181308c18046c802473ac11972fc1495e0418c740c14b161406d163409616440c859980d7002002f46dc01565b403b46ec01c65c403c479c020667407447fc02366d40820d4801f0d440130d5c1034220011164c00e30c400d9eac0271abc0020484005439401600008e31ab011f00880614280011002402d0d4401308f40010001088238c01103e058a06d4589075d64e044d61a06210cd07d50990298c2e004058f03dcc2d0290c29028cc21028962201f9ca600e50a101551a20090591032058d0259666035c00800bd7250d991b7005596d00ed1bb007197100f1ceb04651e7008199d01d0c230600c250604c270608c2b060dd03052dcb701a92cc0021eea0178352007c351004c35700499b5090996900cc5930038c3100350e50058e66006c6af000800047f91b242248e31ab011f0090198161c076163c0951624084162c0dd588807e5878048586c18942841b6427425042601fa77640727754071774008f08e0003613c33a08dc2b51ef42d11f0c2d81eec2d01efc2d535201944af000630bc0e47b6804a729c1466564028398c1a94b440047bbc02e4b540097bcc0414c040077c7c0424c240217c9c075002002f164c00e08f40011f240171f1c0329a44014399801b00012cd4689089238c6ac0d4c11f0090198161c076163c0951624084162c0dd588807e5878048586c189002002f42841b6427425042601fa42200d277640727754071774008f77000a808e0003613c33a60fc16808dc2b535202791ef42d11f0c2d81eec2d01efc2d54b300084af00067ba805e7b6804a65a4033656402846cc261468c01a4b440047bbc02e4b540097bcc0414c040077c7c0424c240217c9c075164c00e08f40011f240171f1c03234ec018399801b00017345c908e30d4c11d00740131aac0371a9c0361a7c03e1aa41671a9404c1a8c0b01a840975e000495d9414a5cd405d5cb41155ca40bd0488000047c024002002f047401a422003f5c943661ab401d47fc02347a809d478817346c803346a80b3469809b66d410f4688028668015f666015165a012065800f165700d97b680d165600351abc002048400500008e30d44013004c6ab0a4c6a70a4869f0d3d76c0fa1cef0e6d0d109250980931cb606fd735008908c0ac1caa098172904297390588c2e00406a904b46a503f46a303f06a103ecc2d0290c29028cc210288c2b060cc270608c250604c2306017810631ca600e5d03052d7250d986ad00746af00090e50058c31003400047f91eb46cd1a7468c11f00240240a5869f076c6a103ec6a303f06a503f46a904b46af00080005e017351ab002201241220315781077e7ab009d0e5005800047f86ad00743671f240171f1c03208f40010000d3b006015c08f400100007c9005c0955878048163800b42741b1161c16072ec148583c25b46dc01542302b065b40f372a82607bb80045ca410a30b80104b4001d5ce416230b40a430a40a330840a230ac183309c1823094181308c180614c04f1aa412d1a940fd1a8c0fc1a840fb7298039740c14b1f0c0cb1efc0311ef40c91eec0895e0418c047800061fc057613c022611c03a610c0341f242e247fc023048c03d047401a4bf00244b300084b100294b00017469809b4af000666d410f46880287c680da7ba80817b880c27b7809165700d97b680d165600350d4001f0d4c0260d5c1032388018162c22a1624229588c20842800445c9436616440c81634096161406d1ab41d359980d7002002f4220001164c00e399801b1abc00230c400d1f1c03204840059eac0274394016000023d00040f24c6400c4c040074b540094b4400446dc0157cdc01e7c7c0427bcc0417bbc02e65b403b23880181f1c032399801b000035308f4026000011f051811d0551ca603911fe03311a30b891e601e11ba01dcc2e065189a01612bc00191b603c988200998560060d490691319003012300f5eda00b1301001ce630ef92d500252d100107c800e1f3700799b50209f1f0109ef30105eef00b8352007c35700c035101906ad074c00800bd08800050a0011012100150e500586af00087c700ca6910050e66006e7ab009c000238823d0060000047c146047415472980e447f80cc468c2e2479807846e807730b819462680584af000646d80f26208026615801835241a44c6400c048c03d7b6802c398c3c24c040074b540094b440041f200387cdc01e,
0x15c94015468c0080000123002c1d2238c00b9eac02739940070000d4a001c00f23900040001dd8003406c399801b2390004000035600300ae239000400007bb002421f239000400011a3002005f23900040000e65001c0ac23900040000e630018198161c337162c0f8163c0951624084588807e59883da59381135878048002002f42841b643843b943342b6427425042200d2352004b352c00c78643ff78140aa7764072775407108e000308dc2b54af00064b300087b6802c4c540d64c040074b540094b440047ba806b66d40827ccc1787c7c0427bcc0417bbc02e351c10d3514142350c10c350414134fc14034f413f0d4801f77000230d5c062164c00e34ec01808f40011f1c0321f24017399801b238c00b0d4401100008e40010198162c0dd161c076586c189163c0951624084588807e426024c5878048002002f30b801072d81bf42740b642201d130b40a430a40a330840a25cd40b54284065729803946c80b746dc07c468818577000231a9428f048c02b5cf42e5309417c309c39472fc14946ec01c308c39630ac17f73ac119479c01d7754071774008f613c33a1f0c2d84c040077c7c0421efc2d51eec2d04b440047bbc02e1ef42d14c240217c9c07508e000308dc2b54af00067b6802c66d40824b300087ba806b0d4801f0d5c062164c00e30c400d04780009eac0275c94015238c00b0d44011399801b1f1c0321f2401708f40010000d4b239000c01551ff03a11b701f0d4a012d1a21060d4906d9e1d00a9dd901c9dd501c4238000c2370ad52bc00192cc00213190031eda00b12d500252d10011eea01adf3700799b50209ef30105eef00b8d470434d450508d430430d410504d3f0500d3d04fc352007ddc0008d1e700751bb007035701888e500010a000686ad004cd3b006023d00047c700c87c9005ce66006c8e3002c351004400004780000e7dd020ba4c2e065011c00011fe0170d490af01230064d4a0749e1c01811a3087ce65017ce6302b108800b400800290a000690e500587c700ca69100506ad004c121001572500567ab009c8e3002c000239411e000010b30b819472f826235243ad46e8054776000f398c0ac2390023770436135281d23994022468c01a0470000048c0201f1c0329a440141ab40139eac027238c00b5c94015048400500010a0047801a003c7c506847c106807b905a47c301e87bd01e47bf00c585603b9887024184f01c0238000c23705387bb02b92cd016996902492d40145970030d30501a19a1054035601b07c700c87c9005c23d0004e66006c00077608e5003c0a860fc16808e00031ef42d11f0c2d81eec2d01efc2d508dc2b54af00064b300087b6802c4c240214c040074b440047ba806b66d40827c9c0757c7c0427bbc02e0d4801f0d5c0621f1c0321f2401708f4001399801b238c00b0d440110001dc023900230208352007d9b400b03570189edb02348e5017c35100448e3002c0004688e6500881d2352c07c39942c846d812b479c01d46ec01c775407108e000308dc2b54af00064b300087b6802c4b440047ba806b66d40827bbc02e0d4801f0d5c062239421f46880199eac027238c00b1abc00208f40011f1c0321f24017399801b0d440115c9401500010a0048c0200748e650b24d4b0355e0502a9301001df1f0108238000c2370ad52bc0019eda00b19b502092cc0021eea01ac352007c357018a7ab009c8e3002c3510044e66006c7c700c87c9005c23d0004000479c8e400741d23994253352c0d477640724b540097bcc04108e000308dc2b54af00067b6802c66d40824b300087ba806b0d4801f0d5c0629eac027238c00b0d44011399801b1f1c0321f2401708f400100011bb239001c0d986af00086ad004c0005c94015007c357018835302088e5087d9b400b11a20065edb0199725067908900bd0a100281220314009074c35100448e3002c23d00046af000a7ab009c0001ab401301908e3002c0000d44011074c6ac002c00800bd08800467ab009c000238c00b06d8d480651dd901c8c2f0938238000dcbf0f90237010173c0a3d83f05a06a40a587bd0b447c30b607bb0b407bf0b546a908c86a308c46a108c069f076d2bc00197340075eda012811c000195900a012300651a301550a0002c11f00891ff008d3090085301001d1e700812d500251bb00712d100111b700559b50209f2701d5f1f010999d01d1ef3010597100f1eef00b996d00ec352007c357040d7250d98e6306a4351004d08800447c700ca691005023d00047c9005c6af0008e66006c1210014c310034000238c6ac002c00b162c0f816241995938113594c20943342b64340251352041878200f077000a878140aa4c1002508e00037c8809408dc040668409d621c25e60fc16847ac2e73514380350436f34fc36d34f436c1ef42d11f0c2d81eec2d01efc2d55db42914af00061a902967b6804a1aa42321a8c2311a842301a7c1db65640285cd001d468c01a0470000163c0f7,
0x100b508900040080000000000000a4280000000000800000e29eac027468c008048c00b46ac00c469c00f30ac009309c005308c011309400446cc010729c00e478c01247f8001000108900040431a8c0031a94002398c00646e800d04780001ab4013352401400010a0000005c3528007787000100011fe00042bc439401678700010000d4900501f172ac0150000c2300442b373bc0110000c2b00240a572dc0140000c27001413d72bc0090000c2500100b05cb400500006a3000c11e08e00014c60004626c0030001e1c00041140478000469c00f0001cab005418b047800047ac0110001cef004406a047800046cc0100001cb7005008e047800046ac00c0001caf00241be047800046ac00c000172d00142581f1c0321efc0031eec0091f0c0051f240171ef4014000189b000c1433528007780401200011e300480a73528007771400f00011a7003c1443528007782401100011eb00440533528007774401000011b300400d33528007772400c00011ab003007a621c00500007c30014079621c00500007bd0050031613c00300007bf000c14f4bf401508e00010001e0100480ec4b0400f08e00010001dc5003c26c4c1401908e00010001e0900440804b3401108e00010001dd100400d84b1401008e00010001dc900300904c1401908e0001000188700140704b3401108e0001000184f000c00308f400108dc0050000238000404e1f1c0324b400124c000181eec0091f240174c60004000023700140bf1eec00904840051abc00208f40014b340114b400124b500144c00018048c00b35280071ab40131f1c0324c600044c1401900006a50008047239000466d000c000131800100682390004668401a0001305006405b239000466700190001300006009c2390004666401800012fd0054051239000465c001500012d40050046239000465b001400012d0004805a239000465a401100012cd004408b2390004658401000012c5004007b2390004657400f00012c1003c054776000d352800700011ba00340120d5800c00019b400301500d5800c00019a100680930d5800c000199c00640f40d5800c000199900600c30d5800c000197000540730d5800c000196c00500920d5800c000196900440ab0d5800c000196100400c10d5800c000195d003c1460478000468c0080001ca70038019]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 14 c_P (by decide +kernel)

def R0 : ℕ → Bool := fun _ => true
def R1 : ℕ → Bool := fun r => R0 r && !r.testBit 0
def R2 : ℕ → Bool := fun r => R1 r && !r.testBit 4
def R3 : ℕ → Bool := fun r => R2 r && !r.testBit 6

set_option maxRecDepth 100000 in
theorem rows_ok : ∀ r ∈ rows, R3 r = true := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1334441922242516066370932656272900437 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    8 ≤ t := by
  rintro t ⟨C0, hC0, hs0, hev0⟩
  have e0 : ∀ r, R0 r = true → C0.eval (xr 7 r) = rowFun 7 fn r :=
    fun r _ => hev0 (fun i => r.testBit i)
  have hs : C0.gates.length ≤ t := hs0
  obtain ⟨C1, hC1, hs1, e1⟩ := elim_step0 7 0 (by decide) (rowFun 7 fn) R0 1 0 0 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C0 hC0 e0
  obtain ⟨C2, hC2, hs2, e2⟩ := elim_step0 7 4 (by decide) (rowFun 7 fn) R1 20 4 0 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C1 hC1 e1
  obtain ⟨C3, hC3, hs3, e3⟩ := elim_step0 7 6 (by decide) (rowFun 7 fn) R2 66 2 0 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C2 hC2 e2
  by_contra hlt
  exact unsat (sat_of_rows 7 4 (rowFun 7 fn) rows (by decide) C3 hC3 (by omega)
    (fun r hr => e3 r (rows_ok r hr)))

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [5, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [10, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [13]] 14

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 8 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_94004__k8

theorem PEqualNP.Outside.V_meta_94004__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1334441922242516066370932656272900437 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1334441922242516066370932656272900437 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94004__k8.upper, PEqualNP.Outside.V_meta_94004__k8.lower⟩
