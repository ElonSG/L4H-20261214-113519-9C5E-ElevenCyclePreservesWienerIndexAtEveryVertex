import Target

open SimpleGraph

theorem Soltes.distance_of_labels {V : Type*} (G : SimpleGraph V) (label : V → V → ℕ)
    (hzero : ∀ u v, label u v = 0 ↔ u = v)
    (hstep : ∀ u v w, G.Adj u v → label u w ≤ label v w + 1)
    (hprev : ∀ u v, label u v ≠ 0 → ∃ w, G.Adj u w ∧ label w v + 1 = label u v)
    (u v : V) : G.Reachable u v ∧ G.dist u v = label u v := by
  have hexact (x : V) : ∃ p : G.Walk x v, p.length = label x v := by
    generalize h : label x v = k
    induction k using Nat.strong_induction_on generalizing x with
    | h k ih =>
      by_cases hz : k = 0
      · have hv : x = v := (hzero _ _).mp (h.trans hz)
        subst x
        exact ⟨Walk.nil, hz.symm⟩
      · obtain ⟨w, ha, hl⟩ := hprev x v (h ▸ hz)
        obtain ⟨p, hp⟩ := ih (label w v) (by omega) w rfl
        exact ⟨Walk.cons ha p, by simp [hp]; omega⟩
  have hbound : ∀ {x y : V} (p : G.Walk x y), label x y ≤ p.length := by
    intro x y p
    induction p with
    | @nil a => simpa using ((hzero a a).mpr rfl).le
    | @cons a b c ha p ih =>
      exact (hstep a b c ha).trans (Nat.add_le_add_right ih 1)
  obtain ⟨p, hp⟩ := hexact u
  have hreach : G.Reachable u v := ⟨p⟩
  obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
  exact ⟨hreach, le_antisymm ((G.dist_le p).trans_eq hp) ((hbound q).trans_eq hq)⟩

def Soltes.cycleLabel (u v : Fin 11) : ℕ := min (u - v).val (v - u).val

def Soltes.pathLabel (x u v : Fin 11) : ℕ :=
  max (u - x).val (v - x).val - min (u - x).val (v - x).val

theorem Soltes.cycleResult (u v : Fin 11) :
    (cycleGraph 11).Reachable u v ∧ (cycleGraph 11).dist u v = Soltes.cycleLabel u v := by
  apply Soltes.distance_of_labels
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem Soltes.pathResult (x : Fin 11) (u v : {y : Fin 11 // y ∉ ({x} : Finset (Fin 11))}) :
    (deleteVertices (cycleGraph 11) {x}).Reachable u v ∧
      (deleteVertices (cycleGraph 11) {x}).dist u v = Soltes.pathLabel x u.val v.val := by
  let D := deleteVertices (cycleGraph 11) {x}
  refine Soltes.distance_of_labels D
    (fun a b : {y : Fin 11 // y ∉ ({x} : Finset (Fin 11))} => Soltes.pathLabel x a.val b.val)
    ?_ ?_ ?_ u v
  · have h : ∀ x u v : Fin 11, Soltes.pathLabel x u v = 0 ↔ u = v := by decide +kernel
    exact fun a b => (h x a.val b.val).trans Subtype.ext_iff.symm
  · have h : ∀ x u v w : Fin 11, u ≠ x → v ≠ x → w ≠ x → (cycleGraph 11).Adj u v →
        Soltes.pathLabel x u w ≤ Soltes.pathLabel x v w + 1 := by decide +kernel
    intro a b c ha
    exact h x a.val b.val c.val (by simpa using a.property) (by simpa using b.property)
      (by simpa using c.property) ha
  · have h : ∀ x u v : Fin 11, u ≠ x → v ≠ x → Soltes.pathLabel x u v ≠ 0 →
        ∃ w : Fin 11, w ≠ x ∧ (cycleGraph 11).Adj u w ∧
          Soltes.pathLabel x w v + 1 = Soltes.pathLabel x u v := by decide +kernel
    intro a b hab
    obtain ⟨w, hw, ha, hd⟩ := h x a.val b.val (by simpa using a.property)
      (by simpa using b.property) hab
    exact ⟨⟨w, by simpa using hw⟩, ha, hd⟩

theorem Soltes.cycleSum : doubledWiener (cycleGraph 11) = 330 := by
  unfold doubledWiener
  simp_rw [(Soltes.cycleResult _ _).2]
  decide +kernel

def Soltes.remaining (x : Fin 11) (i : Fin 10) : {y : Fin 11 // y ∉ ({x} : Finset (Fin 11))} :=
  ⟨x + i.succ, by
    have h : ∀ (a : Fin 11) (j : Fin 10), a + j.succ ≠ a := by decide +kernel
    simp [h x i]⟩

theorem Soltes.remainingBijective (x : Fin 11) : Function.Bijective (Soltes.remaining x) := by
  have hinj : ∀ (a : Fin 11) (i j : Fin 10), a + i.succ = a + j.succ → i = j := by
    decide +kernel
  have hsurj : ∀ (a b : Fin 11), b ≠ a → ∃ j : Fin 10, a + j.succ = b := by
    decide +kernel
  refine ⟨fun i j h => hinj x i j (congrArg Subtype.val h), ?_⟩
  intro y
  obtain ⟨i, hi⟩ := hsurj x y.val (by simpa using y.property)
  exact ⟨i, Subtype.ext hi⟩

theorem Soltes.pathSum (x : Fin 11) : doubledWiener (deleteVertices (cycleGraph 11) {x}) = 330 := by
  let e := Equiv.ofBijective (Soltes.remaining x) (Soltes.remainingBijective x)
  unfold doubledWiener
  simp_rw [(Soltes.pathResult x _ _).2]
  rw [← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e]
  change (∑ i : Fin 10, ∑ j : Fin 10, Soltes.pathLabel x (x + i.succ) (x + j.succ)) = 330
  have h : ∀ a : Fin 11,
      (∑ i : Fin 10, ∑ j : Fin 10, Soltes.pathLabel a (a + i.succ) (a + j.succ)) = 330 := by
    decide +kernel
  exact h x

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨connected_cycleGraph_add_one, fun x => ⟨?_, (Soltes.pathSum x).trans Soltes.cycleSum.symm⟩⟩
  let : Nonempty {v : Fin 11 // v ∉ ({x} : Finset (Fin 11))} := ⟨Soltes.remaining x 0⟩
  exact ⟨fun u v => (Soltes.pathResult x u v).1⟩
