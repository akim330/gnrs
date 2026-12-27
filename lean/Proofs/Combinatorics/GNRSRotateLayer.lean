import Proofs.Combinatorics.GNRSCylinderColumn

/-!
# One round of moves in one row of a channel

A site moves along whole blocks of a wheel from column l to column h,
where columns are natural numbers read modulo n, and then follows the
radial path of column h up to but excluding the gate on the next row.
A trip concatenates such layers in consecutive rows. Its last gate is
the only vertex added on the final wheel.
-/

noncomputable section
open scoped Classical
namespace GNRS.Rotate
open SimpleGraph Disc Set Round Depth Flat

variable {V : Type*} {G : SimpleGraph V} {n d a b k l h l' h' r s : ℕ} {x : V}

/-- The column at position c on the unrolled cycle. -/
def wrap (o : Fin n) (c : ℕ) : Fin n := ⟨c%n,Nat.mod_lt _ (Nat.zero_lt_of_lt o.isLt)⟩

theorem wrap_next (o : Fin n) (c : ℕ) : Boundary.Next (wrap o c) (wrap o (c+1)) := by
  have pos := Nat.zero_lt_of_lt o.isLt
  have low := Nat.mod_lt c pos
  have e : (c+1)%n = if c%n+1 = n then 0 else c%n+1 := by
    rw [Nat.add_mod_eq_ite]
    have := Nat.mod_le 1 n
    rcases Nat.lt_or_ge 1 n with lt|ge
    · rw [Nat.mod_eq_of_lt lt]
      split_ifs <;> omega
    have : n = 1 := by omega
    subst n
    simp only [Nat.mod_one]
    simp
  unfold Boundary.Next wrap
  simp only
  split_ifs at e <;> omega

theorem wrap_clock (o u j : Fin n) (c : ℕ) : wrap o (Bend.clock u j+n*c) = j := by
  apply Fin.ext
  change (Bend.clock u j+n*c)%n = j.val
  rw [Nat.add_mul_mod_self_left]
  unfold Bend.clock
  split
  · exact Nat.mod_eq_of_lt j.isLt
  rw [Nat.add_mod_left]
  exact Nat.mod_eq_of_lt j.isLt

/-- Positions less than one full turn apart are different columns. -/
theorem wrap_ne (o : Fin n) {c e : ℕ} (ce : c < e) (en : e < c+n) : wrap o c ≠ wrap o e := by
  intro eq
  have h : c%n = e%n := congrArg Fin.val eq
  have dvd := (Nat.modEq_iff_dvd' ce.le).mp h
  exact absurd (Nat.le_of_dvd (by omega) dvd) (by omega)

variable (U : Channel G n d) (o : Fin n)

/-- The blocks of row r in the columns l, …, h, followed by the interior
of the radial path in column h. -/
def layer (r l h : ℕ) : Set V :=
  {z | ∃ c, l ≤ c ∧ c ≤ h ∧ z ∈ nodes ((U.wheel r).block (wrap o c))} ∪
    nodes (U.mid r (wrap o h))

theorem layer_section (lh : l ≤ h) : U.sectionAt r (wrap o h) ⊆ layer U o r l h :=
  fun _ m => m.imp (fun m => ⟨h,lh,le_rfl,m⟩) id

theorem layer_conn (rd : r < d) (lh : l ≤ h) : (G.induce (layer U o r l h)).Connected := by
  -- First join the consecutive blocks, using the edges between them.
  have row : (G.induce {z | ∃ c, l ≤ c ∧ c ≤ h ∧
      z ∈ nodes ((U.wheel r).block (wrap o c))}).Connected := by
    induction h,lh using Nat.le_induction with
    | base =>
      have eq : {z | ∃ c, l ≤ c ∧ c ≤ l ∧ z ∈ nodes ((U.wheel r).block (wrap o c))} =
          nodes ((U.wheel r).block (wrap o l)) := by
        ext z
        exact ⟨fun ⟨c,p,q,m⟩ => le_antisymm q p ▸ m,fun m => ⟨l,le_rfl,le_rfl,m⟩⟩
      rw [eq]
      exact ((U.wheel r).line _).conn
    | succ h lh ih =>
      have eq : {z | ∃ c, l ≤ c ∧ c ≤ h+1 ∧ z ∈ nodes ((U.wheel r).block (wrap o c))} =
          {z | ∃ c, l ≤ c ∧ c ≤ h ∧ z ∈ nodes ((U.wheel r).block (wrap o c))} ∪
            nodes ((U.wheel r).block (wrap o (h+1))) := by
        ext z
        constructor
        · rintro ⟨c,p,q,m⟩
          rcases q.eq_or_lt with rfl|lt
          · exact .inr m
          exact .inl ⟨c,p,by omega,m⟩
        rintro (⟨c,p,q,m⟩|m)
        · exact ⟨c,p,by omega,m⟩
        exact ⟨_,by omega,le_rfl,m⟩
      rw [eq]
      exact connected_induce_union ih.preconnected ((U.wheel r).line _).conn.preconnected
        ⟨h,lh,le_rfl,((U.wheel r).line _).finish⟩ ((U.wheel r).line _).start
        ((U.wheel r).join _ _ (wrap_next o h))
  have joined := induce_union_connected row.preconnected
    (U.section_conn rd (wrap o h)).preconnected
    ⟨_,⟨h,lh,le_rfl,((U.wheel r).line _).start⟩,.inl ((U.wheel r).line _).start⟩
  have eq : layer U o r l h =
      {z | ∃ c, l ≤ c ∧ c ≤ h ∧ z ∈ nodes ((U.wheel r).block (wrap o c))} ∪
        U.sectionAt r (wrap o h) := by
    ext z
    constructor
    · exact fun m => m.imp id .inr
    rintro (m|m)
    · exact .inl m
    exact layer_section U o lh m
  rwa [eq]

/-- A layer stays within its own wheel and the radial interiors above it. -/
theorem layer_sub : layer U o r l h ⊆
    nodes (U.wheel r).rim ∪ {z | ∃ i, z ∈ nodes (U.mid r i)} := by
  rintro z (⟨c,_,_,m⟩|m)
  · exact .inl ((U.wheel r).sub _ m)
  exact .inr ⟨_,m⟩

theorem layer_rim (rs : r ≠ s) (rd : r < d) (sd : s ≤ d) :
    Disjoint (layer U o r l h) (nodes (U.wheel s).rim) := by
  apply Set.disjoint_left.mpr
  intro z m w
  rcases layer_sub U o m with m|⟨i,m⟩
  · exact Set.disjoint_left.mp (U.apart r rd.le s sd rs) m w
  exact Set.disjoint_left.mp (U.clear r rd i s sd) m w

theorem layer_rows (rs : r ≠ s) (rd : r < d) (sd : s < d) :
    Disjoint (layer U o r l h) (layer U o s l' h') := by
  apply Set.disjoint_left.mpr
  intro z m w
  rcases layer_sub U o w with w|⟨j,w⟩
  · exact Set.disjoint_left.mp (layer_rim U o rs rd sd.le) m w
  rcases layer_sub U o m with m|⟨i,m⟩
  · exact Set.disjoint_left.mp (U.clear s sd j r rd.le) w m
  exact Set.disjoint_left.mp (U.disjoint r rd s sd i j (.inl rs)) m w

/-- Two arcs in the same row that do not overlap modulo n. -/
theorem layer_dis (rd : r < d) (lh : l ≤ h) (lh' : l' ≤ h') (one : h < l') (two : h' < l+n) :
    Disjoint (layer U o r l h) (layer U o r l' h') := by
  apply Set.disjoint_left.mpr
  rintro z (⟨c,lc,ch,m⟩|m) (⟨e,le,eh,w⟩|w)
  · exact Set.disjoint_left.mp ((U.wheel r).apart _ _
      (wrap_ne o (c := c) (e := e) (by omega) (by omega))) m w
  · exact Set.disjoint_left.mp (U.clear r rd _ r rd.le) w ((U.wheel r).sub _ m)
  · exact Set.disjoint_left.mp (U.clear r rd _ r rd.le) m ((U.wheel r).sub _ w)
  exact Set.disjoint_left.mp (U.disjoint r rd r rd _ _
    (.inr (wrap_ne o (c := h) (e := h') (by omega) (by omega)))) m w

/-- Layers in k consecutive rows, passing the positions C 0, …, C k. -/
def trip (C : ℕ → ℕ) (a k : ℕ) : Set V := {z | ∃ t < k, z ∈ layer U o (a+t) (C t) (C (t+1))}

/-- The trip together with its last gate. -/
def reserve (C : ℕ → ℕ) (a k : ℕ) : Set V := insert (U.stop (a+k-1) (wrap o (C k))) (trip U o C a k)

variable {C D : ℕ → ℕ}

theorem trip_enter (mono : ∀ t, C t ≤ C (t+1)) (pos : 0 < k) (room : a+k ≤ d) :
    ∃ z ∈ trip U o C a k, G.Adj (U.stop (a+k-1) (wrap o (C k))) z := by
  obtain ⟨z,m,e⟩ := U.last_edge (show a+k-1 < d by omega) (wrap o (C k))
  refine ⟨z,⟨k-1,by omega,?_⟩,e⟩
  have eq : a+(k-1) = a+k-1 := by omega
  rw [eq]
  have step := mono (k-1)
  rw [Nat.sub_add_cancel pos] at step ⊢
  exact layer_section U o step m

theorem trip_conn (mono : ∀ t, C t ≤ C (t+1)) (pos : 0 < k) (room : a+k ≤ d) :
    (G.induce (trip U o C a k)).Connected := by
  induction k,pos using Nat.le_induction with
  | base =>
    have eq : trip U o C a (0+1) = layer U o (a+0) (C 0) (C (0+1)) := by
      ext z
      constructor
      · rintro ⟨t,lt,m⟩
        obtain rfl : t = 0 := by omega
        exact m
      exact fun m => ⟨0,by omega,m⟩
    rw [eq]
    exact layer_conn U o (by omega) (mono 0)
  | succ k pos ih =>
    have eq : trip U o C a (k+1) = trip U o C a k ∪ layer U o (a+k) (C k) (C (k+1)) := by
      ext z
      constructor
      · rintro ⟨t,lt,m⟩
        rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with rfl|lt
        · exact .inr m
        exact .inl ⟨t,lt,m⟩
      rintro (⟨t,lt,m⟩|m)
      · exact ⟨t,by omega,m⟩
      exact ⟨k,by omega,m⟩
    obtain ⟨z,m,e⟩ := trip_enter U o mono pos (show a+k ≤ d by omega)
    rw [eq]
    exact connected_induce_union (ih (by omega)).preconnected
      (layer_conn U o (by omega) (mono k)).preconnected m
      (.inl ⟨C k,le_rfl,mono k,U.stop_block (by omega) (by omega) _⟩) e.symm

theorem reserve_conn (mono : ∀ t, C t ≤ C (t+1)) (pos : 0 < k) (room : a+k ≤ d) :
    (G.induce (reserve U o C a k)).Connected := by
  obtain ⟨z,m,e⟩ := trip_enter U o mono pos room
  exact insert_connected (trip_conn U o mono pos room) m e

theorem trip_rim (room : a+k ≤ d) : Disjoint (trip U o C a k) (nodes (U.wheel (a+k)).rim) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨t,lt,m⟩
  exact Set.disjoint_left.mp (layer_rim U o (by omega) (by omega) room) m

/-- The final wheel is met only in the last gate. -/
theorem reserve_rim (room : a+k ≤ d) (m : x ∈ reserve U o C a k)
    (w : x ∈ nodes (U.wheel (a+k)).rim) : x = U.stop (a+k-1) (wrap o (C k)) :=
  m.resolve_right fun m => Set.disjoint_left.mp (trip_rim U o room) m w

theorem reserve_band (ha : 1 ≤ a) (room : a+k ≤ d) : reserve U o C a k ⊆ U.band a k := by
  rintro z (rfl|⟨t,lt,m⟩)
  · exact .inl ⟨a+k,by omega,le_rfl,U.stop_rim (by omega) room _⟩
  rcases layer_sub U o m with m|⟨i,m⟩
  · exact .inl ⟨a+t,by omega,by omega,m⟩
  exact .inr ⟨a+t,by omega,by omega,i,m⟩

theorem reserve_start (mono : ∀ t, C t ≤ C (t+1)) (ha : 1 ≤ a) (pos : 0 < k) (room : a+k ≤ d) :
    U.stop (a-1) (wrap o (C 0)) ∈ reserve U o C a k :=
  .inr ⟨0,pos,.inl ⟨C 0,le_rfl,mono 0,U.stop_block ha (by omega) _⟩⟩

/-- Trips that use separate arcs in every row are disjoint. -/
theorem reserve_dis (mc : ∀ t, C t ≤ C (t+1)) (md : ∀ t, D t ≤ D (t+1)) (pos : 0 < k)
    (room : a+k ≤ d) (apart : ∀ t, C (t+1) < D t ∧ D (t+1) < C t+n) :
    Disjoint (reserve U o C a k) (reserve U o D a k) := by
  have rim (E : ℕ → ℕ) : U.stop (a+k-1) (wrap o (E k)) ∈ nodes (U.wheel (a+k)).rim :=
    U.stop_rim (by omega) room _
  apply Set.disjoint_left.mpr
  rintro z (rfl|m) w
  · -- The last gates lie in different columns.
    have e := U.inj (by omega) room (reserve_rim U o room w (rim C))
    have p := apart k
    have q := mc k
    have s := md k
    exact wrap_ne o (c := C k) (e := D k) (by omega) (by omega) e
  rcases w with rfl|w
  · exact Set.disjoint_left.mp (trip_rim U o room) m (rim D)
  obtain ⟨t,tk,m⟩ := m
  obtain ⟨s,sk,w⟩ := w
  by_cases ts : t = s
  · subst s
    exact Set.disjoint_left.mp (layer_dis U o (by omega) (mc t) (md t)
      (apart t).1 (apart t).2) m w
  exact Set.disjoint_left.mp (layer_rows U o (by omega) (by omega) (by omega)) m w

#print axioms wrap_next
#print axioms wrap_clock
#print axioms wrap_ne
#print axioms layer_section
#print axioms layer_conn
#print axioms layer_sub
#print axioms layer_rim
#print axioms layer_rows
#print axioms layer_dis
#print axioms trip_enter
#print axioms trip_conn
#print axioms reserve_conn
#print axioms trip_rim
#print axioms reserve_rim
#print axioms reserve_band
#print axioms reserve_start
#print axioms reserve_dis

end GNRS.Rotate
