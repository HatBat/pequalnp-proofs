import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125905__k8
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

def fn (x : Fin 6 → Bool) : Bool := (18446743712679653537 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,4,8,12]

def F : List (List ℕ) := enc2 6 3 (rowFun 6 fn) rows

def c_Kw_0 : List Nat := [
0x24e910000121544823e000047a3a008e000000000000000000000011b5393498220000000000000000000012c36a652c6a32a4518e0de6e369b0d66a00000000000000000000000000000000000000000000000000000000000000000288d26833a84cc650000000000000000000000000000000000000000000000000000000000000008c45cc8a04f98c009e8b4553b1489c49380088a6c009a004406e620d185330f10c3a1b0c00002170a84c200000838ac06080000131060041400000000000008200000004bc0e040080c0000007fbf9fafc7dbe9f22a000012c0000000526000044000008064be00000000ef80003c3000000012a00001280000000801c490000000947bbd80000000a000f52f3d000f34980090f2003c4000078249de0000175dc00002446c902e000005b768000000760d5d6ea7480000e8738011ee60000000007280000e47191c0000000008c00000d000004723400004622c000d2d2280000001640000000004e584480000000015c0000000003e0071114884321104800070b81bede2b221badc0021db68642b69088341001b20000001b0000000000d76b355a88169b49a2006833d9c803f9f8007d3e334f67a3c80000003c33000000032d940064b20ee002a8018e761f8f8ea741e8f00000630cce600000982e000000000c52a1c8180b0b09414090031000c32985428241184c2400290000000613040000003017ebe5e80064bc5d80000ba188c05e00170b400b9002e16eb65aad16600592c4a200582bc005027ab8763a1c8000000388000000002b558ab382a952060f0b0021d02808081c]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 9 c_Kw

def c_P_0 : List Nat := [
0x105725e80b625a002002011a265031098c13825d04c898413625f04d2f2c0f0007003899c0040008351c88e364b303c029c97a07c25d81ed79408d00481dc96e07f0002f48e4471b25f12d096426600301dc15a265058898c16097a02d8000e4471b25b12d096426600481dc0de25e00225881c625d053096c098008046899413e26308a8984224bcb03d12d80564b903912f419e4bb06712d40fc4b303e801c00e26700112fc0540008352f4ce4471b38500100e40cb25b01c978607725981f496a07e00041a97a671b25c80100e40ba50883d94100f404d000c1320f23d80164bd808a67b0230f7205455380a413e04d1ca000071e00a1c4802470e0081c6805471601654f004072200b54b001872607104e80d907e09642383ec72e0f842703c4000c6017e04d413a07200482b44ce00213182744ca06300041a8e364b925b12d096400403900705f60bd17c82f05e60bb17882e85ea0c017b83045fe07300028414122fc05d0074aaa0a12a981a0aa20672a58194a920642a6821ca9e0552ab81d220202000031a05fa09e0438074a9e0662a682805f80212aa837caa60de2a88374a960dc2a4836cbd601a1ca000071e00a1c4802470e0081c6805471601654f004072200b54b00187260713918308aae074880808107e09642383ec72e0f88cb839400106a63484d418805117e00705ea03117d80c05f202f17b80b85e602d17880b14220f5504024940009104c000c1360936340308f50057677022cf600592f602299ec08c3dc815154e02904f81347280001c780287120091c3802071a0151c5805953c0101c8802d52c0061c981c45fe07304e80d907e09642383ec72e0f842703c400106a39184d418401d2a981a0aa20672a58194a9206417e0084aaa0e02a78154a9a0872f580687280001c780287120091c3802071a0151c5805953c0101c8802d52c0061c981c4aae074880808107e09642383ec72e0f88cb839400106a6341c8c26a0c20568980008973075897c23425d053096c09800038d92d89684b213309904c400905680104be03a12e80e44b60384b9039800401b130844c00e00713380084c609d132818c00106a38d92e40100040390391786077001006c97002b002816896e07a5e9029c97a07c25d81ec96a07925981e179408d25f80a84ce00200383880121218358064e460c638d01c8e24071385830951e09454b001953c01055380a509c0f142383ed07e09641b03e800039309a81c40564b906692dc0fe0005e912f89784ba25a12c814e00413081404ca04f13181384be03a12e80e44b60384bd83b12e40e9002006c0060e70002f28e4471b133002000c08d04497a814e71a0390e480003950629ec40183870040e2401238d00a8e3c014391005aa5800c38b00b2a780205ec0450e5c1f084707da0fc12c00067b04d41180882f5029ce240711c9000072a0c43d4809870e0081c4802471a0151c7802872200b54b001871601654f0040bd808a1cb83e108e0fb41f8258000cee09a822c240394025c4040400002f604d4114109880808000055703a04222020200000bfc0e6107880808000009d01b000072211f1c7847871211d1c3847026800109883f825e05f1c681d071607355383f4bd208d2f38230bc208b2ef82299fc0fc1c9806472a036835008072e0f809983dd09c0f100044040400052f28160bc605667b803d9de00e2f6843cbd60618350080bbe08a2f0822cbce08c2f482359fc0fc2f783e508e0fb41f825800110109883f800038d0128e2c048a9f00c2a5c02e13000084bc01aa8f07e84d405239101f0e3c07a38901e0e1c07639501b0e4c03306a0100e5c1f084707da0fc12c13307ba0d81f484e0788002202aa707e800071a0251c5809153e01854b805c26000109a80a472203e1c780f471203c1c380ed54c0fc09780a072a0361c980660d40201cb83e108e0fb41f82582660f742703c400110167f03f000038d0118e2c04439501b0e4c03306a0100e1c07638901e0e3c07a39101f0e5c1f0000880aa9d51e0fd0000e4401638f0050e240123870042a5800c13400084c412a38d03a0e2c0e639501b0e4c03306a01004bc05039707c20fc12c13307ba1381e2000880b3f954c0fc08238881e200042703c4206e22078800108e0fb04b38881e200041f82581fee22078800106c0fa086c65c1ca0002f783e4219197072800072e0f8085c65c1ca00009983dc20b1970728001c440f1080b8781f0712072b88420400604b9ea01e2e2304b41a804009c08320f81ef10008704c8214e1307cb8541f4e1707db8641f8e1b07eb8741fce25080000232e0e5,
0x100300020d471a38595509642fc13200b00ea3920042a980be84e0788000e4455417e04bc0580465dd831c00801b25a005800e007001811400106a4b11c68e164b20040058052263055898415425f03780012c626613200a402a0003850bf013e0150000e5402a39100a0e3c02638d0118e2c0443890090e1c022ce600faa3801a12e00084c403839301b84d400c13307ba0d81f439707c0000e142fc04f805400a5eb00d17a414a5e705217841465df0510e500965ed00e17940b05e302b33dc01ecef00717bc1f3197072c40404084707da0fc12c00017e04c413e01c00e0bd40622fb0180be405e2f70170bcc05a2f1016282004ea000239ec40187a901333bc01ccf70078bfc0e684707da0fc12c0002f68bf026209f00e00705ea03117d80c05f202f17b80b85e602d17880b1410027500011cf6200c3d480999ee00f67780382600010978034bd80055478148bd60372f481b8bce06d2f281b0bc606b2f081a8bbe06917f81cd08e0fb41f82582660f709a801906c0fa2f783e632e0e50001c287262fc04f80dc0382f50188bec0602f90178bdc05c2f30168bc4058a08013a80008e7b10061ea404ccf7007b3bc01c09e00184c000209b02e026406a12f00697b000a7a001faa3c0a45eb01b97a40dc5e703697940d85e303597840d45df0348e480809f90058bf403ac510080bfc0e684707da0fc12c09d01b04cc1ee13500320d81f45ef07cc65c1ca0008351c28aa804000e954c0d0551033953c0cc54d050152c0ca549032155c0e91010100000aa82fd00e80007220141c7804c7120121c3804471a0251c5809151c04954f806152e0171ca80699ce0e10980004bd4021097802072e0f841b03e908e0fb41f825a32e0e509983dc26a00600041a8e145541c90bf008004909800059ce01e0978034bd80055478148bd60372f481b8bce06d2f281b0bc606b2f081a8bbe06941b03e82660f709a8018bde0f98cb83940007a03850e4c07e0102a78200000c512aa004000825d054896c1500004b189984c8262130097805202b25e83289760c925b83209720cc5dd01197960e8002006c006045003801c97e02a00041a92c471a38592d096400800b0014bda04a2f58068bbe03f2f08100bc60412f28108bce0432f48110bde0f98cb839426a006000339c72a0150050bf423609e001826c02a0990481ee00667a000f1ec40185ec002b3dc0bc5eb01baa78064cfe014177c07e5e1020178c0825e5021179c0865e9022339803ec51008153c1b2c61004827406c5ef07ca11c1f719707284d400c83607d21381e200038d955072612f00482fc5f800b50483cd3f005c0003140f607a138d826c02a01d2a98350aa20d32a68348a960d12a48340aae0740003144aa854e00800705f60b717c82d85ee0b517a82d05e60b317882c85fe07300027e45f800b05d2844090a080138000f727b017e027c0140ba508812141002704f000c13209004d8174f700333d00078f6200c2f600159ee05e2f580dd53c0321c900205fa0666288200a9c01d2a98214aa20842a6820ca960822a482059fc0282ef80fcbc20402f18104bca0422f3810cbd2044673007c13a0362f783e508e0fb8cb839426a0068808080aae07441b03e909c0f10003184e3655409780240345ea0108e500003870088e2402438b0110e3404638f0098e44028a8e006c1ac0111970728e5c1f083607d0000aa839217e04bc01004a2f600147280002f581847260191c380447120121c5808871a0231c7804c7220145470034bbe03f2f08100bc60412f28108bce0432f481119cc01f8cb839426a0062f783e472e0f841b03e800106b097802000609b04982641dec6802ab1641ae54e00e954c10a551042153410654b0411524102c6004e95540c02fd04c41a80b209f0269ee40a83940000e4c0e27a802bb3b81165ec0450e2c02c3910058e3c01438d00a8e240123870042a9c052a9e0082a5800c09d01b155c0e839707c21381e284707da0fc12c00009a80180382f50188bec0602f90178bdc05c2f30168bc4058a080492800122098001826c1dac5006b1c280e400502d2f480ee4b502d92cc0f071a06d318013a5540108bf410ec690621c8c1844bf015099c0040070039ea00aecee0459ec00b25ec04533d81187a1061aa3c1285eb00d027c09a3940000e3c0143890048e1c01038d00a8e2c02ca9e0080e44016a960030e4c0e22ff039827406c83f04b211c1f639707c465c1ca83607d00020d413502c82bc4b80044bd016c4b604c00402344ca09e13184504c211112f8441796079003801c4ce00225981e000106a3911c6c96a05b,
0x40e506b0021c8c00071a0061c2c014bd200080140040000000168e460005e9000400000500101dc00e007133800897e0093918000e3400c25a800c9660010002f4800205b8358010e3400c39180000004b500181e20d600438d0030e4600000012cc00205117e000d4220000001c8c00004804f0020f7000000028440000332f600659fc0000001ee0000095098000509c0f15538000000cfe000000072203e1c780f471203c1c380ec7260061ca801471a00b1c5803872e0f80002a9c0000b817e000d3f200a0001c2c0140ee04f0020f4000d00027e401405354b8018e2400a0000e4c00c01638900280007a000682f85f8003504003000071a00602e45f80035000028000712005009c13c0083d88030000a08006011c13c0083d48028000a000050030bd801967b80340007b1006009553e00b0000e340160262f600659de00a0001ea401402454b801800038b007003d08e0fb0980004000cf7006806108e0fb0980004000a9f005803907e0960980004000cef005005d07e0960980004000a97003000426a00609983dc25e00a00004c00020485080144f7003339100699fc02804f00205f80032f6006509c0f100004bc0140a117e000e2020202aa002000009e00400aa0d600400012fc0120028358010000267001001e0d6004000001c00e01d17e000c00055400402605f800300041ac00800304d817413e00a3d880319ee05e54f00c81320351c90000f700333d000787220141c7804c71a0231c580887120121c380459fc028673007d51c00d09700042620096300218e340042aa00213f200b04e80d8bd801942383ec72a0051cb83e109c0f141b03e82660f709a80180002fc001800c13203504d8174f400103d8803072603204f80719ee00f54f80613f200b6300218aa800838d001013a0362f6006508e0fb0000bf026200907802680067a9013027c038cef00704c000212f00d026406a7a000b31601b07230479c4811c97a02825ac0e0260002098c09c25f01d097407225b01c25c806800800a89940129f9005899c00506b030155001009d01b17b003283f04b04cc1ee1350030000e342fc00200007260751c8805071e0131c6808c7160221c4804870e011553017d51c00d1ca801472e0f842703c506c0fa0001c8825e01a00b84c0002a9602984bc03e392008339c03c83f04b04cc1ee13500320d81f45ec00c8000f4071300b0119776076002006c964016003801c0060454b180a44ce00213280260d60602aa0020e140150001c685f800800a8068f4202d628835413e0154fc802caa80080001c285f80150080e4c07e5ec00c8000f4070a00d012e2020201ca80140005ec00c8014bd601a2f28464bc61188cb839400039500280007220141c7804c7120121c3804471a0251c5809151c04954f806152e017098000425e01f673807872a04a1cb83e106c0fa42383ed07e09609983dc26a0068cb83940007a02f68e4802011725e00ac01203425d845897206325b827c96a09e25981892e604f25f80a800106a38d099401200800015505f80080049c2808106b04b801c1d471b0040000aa82fc00400589660624b182b001202113200b000106a38d1c2caa82fc00480007220141c7804c7120121c3804551c0496738078f4202d2f6012c72a0052f2816071a0252f1815871602404f80719ee00f54f80619de00e54b805cbd60611c98064260001835002425e0084fc802d8a20101cb83e106c0fa880808108e0fb41f82582660f709a801800071b2aa0bf001000304d817013203504e80d8000c504fc1e8413c02d00297b40945e9052979c1485e1051977c1445ef07cc65c1ca1350030000bd45e42f10e5400a04f4b900d04c802c38d802400106a38595505f80090108084bd60891c980c99ee00f54f8060260001097802108e0fb09983dc26a00600041a8e3655417e00240123920040000e3655417e04bc0100344b980e001001b12d001000a04613182704ba099130826c4be09a5dd81d896402c003801c0060454b180a44ce00200041a8e3470b2aa0bf04c802c01097ac110393029b3bc01ca9700b84c000212f0161c8c11e71204725e80a096b0380980008263027097c07425d01ca5c806825b026002002c963014899c00483f04b04cc1ee135]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

def R0 : ℕ → Bool := fun _ => true
def R1 : ℕ → Bool := fun r => R0 r && !r.testBit 0
def R2 : ℕ → Bool := fun r => R1 r && !r.testBit 1
def R3 : ℕ → Bool := fun r => R2 r && !r.testBit 4
def R4 : ℕ → Bool := fun r => R3 r && !r.testBit 5

set_option maxRecDepth 100000 in
theorem rows_ok : ∀ r ∈ rows, R4 r = true := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743712679653537 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    8 ≤ t := by
  rintro t ⟨C0, hC0, hs0, hev0⟩
  have e0 : ∀ r, R0 r = true → C0.eval (xr 6 r) = rowFun 6 fn r :=
    fun r _ => hev0 (fun i => r.testBit i)
  have hs : C0.gates.length ≤ t := hs0
  obtain ⟨C1, hC1, hs1, e1⟩ := elim_step0 6 0 (by decide) (rowFun 6 fn) R0 1 0 0 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C0 hC0 e0
  obtain ⟨C2, hC2, hs2, e2⟩ := elim_step0 6 1 (by decide) (rowFun 6 fn) R1 2 0 0 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C1 hC1 e1
  obtain ⟨C3, hC3, hs3, e3⟩ := elim_step0 6 4 (by decide) (rowFun 6 fn) R2 16 0 0 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C2 hC2 e2
  obtain ⟨C4, hC4, hs4, e4⟩ := elim_step0 6 5 (by decide) (rowFun 6 fn) R3 40 8 0 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) C3 hC3 e3
  by_contra hlt
  exact unsat (sat_of_rows 6 3 (rowFun 6 fn) rows (by decide) C4 hC4 (by omega)
    (fun r hr => e4 r (rows_ok r hr)))

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [7, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 12]] 13

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 fn 8 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_125905__k8

theorem PEqualNP.Outside.V_meta_125905__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743712679653537 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743712679653537 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125905__k8.upper, PEqualNP.Outside.V_meta_125905__k8.lower⟩
