import Proofs.Combinatorics.GNRSJoiningChild

/-!
# The pattern recorded beside the ring around the second strip

The bars strictly between the two spare bars miss the new cell, and so do
the parent's columns which continue them. A vertex of such a column in the
common society lies on the ring's own column up to the inner row, or
strictly beyond that row. The first part misses the long sector by the
choice of the forks, and the second part is beyond all of the new cell.
On the first row the column could still meet a side of the strip. But the
short sector and the outer parts of the strip share only pins of other
columns there.

So the recorded pattern of these bars lies beside the new cell.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc List Column Depth Depth.Surface Round Flat Steiner Bend Strip Function
  Flat.ThreeCuts.Second Flat.Channel.Fan

universe u
variable {V : Type u} [Fintype V]

omit [Fintype V] in
/-- Three consecutive arcs of a simple list meet only at their ends. -/
theorem outer_arcs {X Y L : List V} {s p q t z : V} (nd : (X ++ p :: (Y ++ q :: L)).Nodup)
    (out : z ∈ nodes (Depth.segment s X p) ∨ z ∈ nodes (Depth.segment q L t))
    (mid : z ∈ nodes (Depth.segment p Y q)) : z = s ∨ z = p ∨ z = q ∨ z = t := by
  simp only [Depth.segment,mem_nodes,mem_cons,mem_append,not_mem_nil,or_false] at out mid
  simp only [nodup_append,nodup_cons,mem_append,mem_cons] at nd
  obtain ⟨-,⟨-,-,-,h⟩,k⟩ := nd
  rcases mid with m | m | m
  · exact .inr (.inl m)
  · rcases out with (o | o | o) | (o | o | o)
    · exact .inl o
    · exact (k z o z (.inr (.inl m)) rfl).elim
    · exact .inr (.inl o)
    · exact .inr (.inr (.inl o))
    · exact (h z m z (.inr o) rfl).elim
    exact .inr (.inr (.inr o))
  exact .inr (.inr (.inl m))

/-- On the first row the short sector lies in the mouth of the strip. -/
theorem Fork.in_mouth {G P : SimpleGraph V} {Z K R : Set V} {n d a c : ℕ}
    {D : Column.Rotation P} {U : Channel P n d} {l : Halo G Z K R D (U.wheel a).rim}
    {h : Halo G Z K R D (U.wheel c).rim} {conn : Biconnected P K} {p p' z : V} {W : List V}
    (f : Fork (l.sheet conn) (h.sheet conn) p p' W) (sub : h.core ⊆ l.core)
    (hz : z ∈ l.core) (deep : z ∉ h.core) (rim : z ∈ (U.wheel a).rim) (off : z ∉ f.rest) :
    z ∈ nodes (Depth.segment p W p') := by
  rcases (f.core sub).subset hz with m | m | m
  · exact (deep m).elim
  · exact f.mouth_sub p p' (f.top.subset ⟨m,rim⟩)
  exact (off m).elim

/-- In the society, the parent's column runs on the child's own column up
to row β, and strictly beyond row β afterwards. -/
theorem Inside.trace {G E F : SimpleGraph V} {N M : List V} {S T Y Z K : Set V}
    {n₀ d₀ n d s e ρ β : ℕ} {A : Active G S Y N n₀ d₀} {a : Active E T Z M n d}
    {g : Fin n → Fin n₀} {D₀ : Rotation A.P} {D : Rotation a.P}
    {l₀ : Halo (internal G S) Y A.K (nodes A.L) D₀ (A.U.wheel e).rim}
    (w : Inside A a g s e F K l₀)
    (blocks : ∀ i < d, ∀ x, nodes ((A.U.wheel (s+i)).block (g x)) ⊆
      nodes ((a.U.wheel i).block x))
    (u : Nest (internal E T) Z a.K (nodes a.L) D a.U) (hr : 1 ≤ ρ) (rb : ρ < β) (bd : β+1 < d)
    {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel β).rim} (o : Oriented a.U β h)
    (j : Fin n) {z : V} (m : z ∈ A.U.privatePath (s+ρ) e (g j)) (t : z ∈ T) :
    z ∈ a.U.fullColumn ρ β j ∨ z ∈ h.core ∧ z ∉ (a.U.wheel β).rim := by
  -- After row β the column lies in the core of the next row.
  obtain ⟨h',o'⟩ := u.orient (β+1) (by omega) bd
  have late (m : z ∈ A.U.privatePath (s+(β+1)) e (g j)) :
      z ∈ h.core ∧ z ∉ (a.U.wheel β).rim :=
    o'.strict u o (by omega) (Nat.lt_succ_self _) bd.le ((w.column (by omega) bd o' j).2 ⟨m,t⟩)
  rcases m with rfl | ⟨q,lo,hi,m⟩
  · exact .inr (late (.inl rfl))
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ q by omega)
  rcases lt_trichotomy i β with ib | rfl | bi
  · refine .inl (.inl ⟨i,by omega,ib,m.imp (fun m => blocks i (by omega) j m) fun m => ?_⟩)
    rwa [w.mid i (by omega) j]
  · rcases m with m | m
    · exact .inl (.inr (blocks i (by omega) j m))
    -- The step from row β leaves the row at once.
    refine .inr ⟨(w.column (by omega) (by omega) o j).2 ⟨.inr ⟨s+i,le_rfl,hi,.inr m⟩,t⟩,?_⟩
    rw [← w.mid i (by omega) j] at m
    exact fun r => Set.disjoint_left.mp (a.U.clear i (by omega) j i (by omega)) m r
  exact .inr (late (.inr ⟨s+i,by omega,hi,m⟩))

variable {E : SimpleGraph V} {T Z S : Set V} {q m n d : ℕ}
  {f : Fin q → List V} {i : Fin q} {a : Active E T Z (f i) n d} {A : Surface S (Set.range f) m}
  {D : Column.Rotation a.P} {c e : ℕ}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {W K : Set V} {ℓ N M : ℕ}
  {tw : Twin a A h g W K ℓ N M} {D₀ : Column.Rotation (tw.act 0).P}
  {D₁ : Column.Rotation (tw.act 1).P} {r c₁ q₁ k w₀ : ℕ} {b : tw.Cut 0 D₀ r c₁ q₁}
  {b' : tw.Cut 1 D₁ r c₁ q₁} {σ : b.Second b' k w₀} {w δ : ℕ}

namespace Tie
variable (o : Tie tw σ w δ)
include o

variable {t : ℕ} (ht : t < σ.w) (lo : o.x+1 < t) (hi : t+1 < o.y)
include lo hi

/-- A bar between the spare bars misses the new cell. -/
theorem bar_miss : Disjoint (σ.bar t) o.cell := by
  have li := o.cut.li
  have jr := o.cut.jr
  have ht : t < σ.w := by have := σ.last; omega
  have inB : σ.bar t ⊆ o.cut.B := (o.cut.middle.thread t (by omega) (by omega)).sub
  have cuts := o.cut.intact (t := t) (by omega) (by omega) (by omega) (by omega)
  have rb := b.pos
  have rb' := b'.pos
  have room := o.more₀
  have room' := o.more₁
  apply Set.disjoint_left.mpr
  intro z hz m
  have ring : z ∉ o.loop := by
    rintro (((m | m) | m) | m)
    · have eq := Paired.bar_first σ tw.dis (by omega) (by omega) hz (rest_core o.f₀ m)
      refine Set.disjoint_left.mp (o.short t ht lo hi).1
        (Channel.private_full (by omega) (by omega) ?_) m
      rw [eq,Paired.pin_first σ ht]
      exact private_first _ (by omega) (by omega) (by omega) _
    · exact Set.disjoint_left.mp cuts (.inl (o.cut.one.subset ⟨m,inB hz⟩)) hz
    · have eq := Paired.bar_second σ tw.dis (by omega) (by omega) hz (rest_core' o.f₁ m)
      refine Set.disjoint_left.mp (o.short t ht lo hi).2
        (Channel.private_full (by omega) (by omega) ?_) m
      rw [eq,Paired.pin_second σ ht]
      exact private_first _ (by omega) (by omega) (by omega) _
    exact Set.disjoint_left.mp cuts (.inr (o.cut.two.subset ⟨inB hz,m⟩)) hz
  rcases m with (m | m) | m
  · exact m.2 (o.cut.middle_sub (inB hz))
  · exact ring (o.outer_loop (exposed_one.subset m))
  exact ring m

/-- The parent's column at the first end of the bar misses the new cell. -/
theorem first_miss :
    Disjoint (a.U.privatePath (tw.base 0+(r+c₁)) e (tw.col 0 (σ.f ⟨t,ht⟩))) o.cell := by
  have more := o.more₀
  have li := o.cut.li
  have ij := o.cut.ij
  have jr := o.cut.jr
  have last := σ.last
  have rb := b.pos
  have dep := b.depth
  apply Set.disjoint_left.mpr
  intro z hz m
  have hT := (o.cell_held tw.step.sub m).1
  have core := ((tw.place 0).column (by omega) (by omega) b.mid _).2 ⟨hz,hT⟩
  have ring := o.cell_loop m (.inl core)
  have path := (tw.place 0).trace (tw.blocks 0) b.nest (by omega : 1 ≤ r+c₁)
    (by omega : r+c₁ < r+c₁+δ+1) (by omega) o.o₀ _ hz hT
  have off : z ∉ o.f₀.rest := by
    intro s
    rcases path with p | ⟨p,no⟩
    · exact Set.disjoint_left.mp (o.short t ht lo hi).1 p s
    -- Beyond the inner row only the long arc of that row is in the sector.
    have l := o.f₀.rest_low.subset ⟨s,p⟩
    refine no (o.f₀.inner.vertices.symm.subset ?_)
    simp only [Depth.segment,Depth.Strip.two,mem_nodes,mem_cons,mem_append,not_mem_nil,
      or_false] at l ⊢
    tauto
  -- What remains is a vertex of an outer part of the strip on the first row.
  have strip : z ∈ o.cut.A ∨ z ∈ o.cut.C := by
    rcases ring with ((s | s) | s) | s
    · exact (off s).elim
    · exact .inl s
    · exact (Set.disjoint_left.mp (cores_apart tw.dis b b') core (rest_core' o.f₁ s)).elim
    exact .inr s
  have pat : z ∈ σ.patch := strip.elim (o.cut.left_sub ·) (o.cut.right_sub ·)
  have deep : z ∉ o.h₀.core := fun p =>
    Set.disjoint_left.mp (deep_off σ o.o₀ (by omega) (by omega)) p pat
  have col := path.resolve_right fun p => deep p.1
  have mouth := o.f₀.in_mouth (core_sub b o.o₀ (by omega) (by omega)) core deep
    (σ.on_upper pat core) off
  obtain ⟨⟨l,-⟩,-,⟨u,-⟩⟩ := mouths o.cut tw.dis o.pos
  -- Pins of other columns are not on this column.
  have pin (s : ℕ) (hs : s < σ.w) (ne : s ≠ t) : z ≠ σ.pin true s := by
    rintro rfl
    rw [Paired.pin_first σ hs] at col
    exact Set.disjoint_left.mp ((tw.act 0).U.full_apart (by omega)
      fun eq : σ.f ⟨s,hs⟩ = σ.f ⟨t,ht⟩ => ne (congrArg Fin.val (σ.inc.injective eq)))
      (Channel.private_full (by omega) (by omega)
        (private_first _ (by omega) (by omega) (by omega) _)) col
  have nd : σ.box.U.Nodup := σ.ladder.upper_nd
  rw [show σ.box.U = _ from o.cut.upper] at nd
  rcases outer_arcs nd (strip.imp (fun s => l.subset ⟨core,s⟩) fun s => u.subset ⟨core,s⟩)
    mouth with p | p | p | p
  · exact pin σ.l (by omega) (by omega) (p.trans σ.atA)
  · exact pin o.x (by omega) (by omega) p
  · exact pin o.y (by omega) (by omega) p
  exact pin (σ.l+k+1) (by omega) (by omega) (p.trans σ.atB)

/-- The same for the second end, on the second ring. -/
theorem last_miss :
    Disjoint (a.U.privatePath (tw.base 1+(r+c₁)) e (tw.col 1 (σ.g ⟨t,ht⟩))) o.cell := by
  have more := o.more₁
  have li := o.cut.li
  have ij := o.cut.ij
  have jr := o.cut.jr
  have last := σ.last
  have rb := b'.pos
  have dep := b'.depth
  apply Set.disjoint_left.mpr
  intro z hz m
  have hT := (o.cell_held tw.step.sub m).1
  have core := ((tw.place 1).column (by omega) (by omega) b'.mid _).2 ⟨hz,hT⟩
  have ring := o.cell_loop m (.inr core)
  have path := (tw.place 1).trace (tw.blocks 1) b'.nest (by omega : 1 ≤ r+c₁)
    (by omega : r+c₁ < r+c₁+δ+1) (by omega) o.o₁ _ hz hT
  have off : z ∉ o.f₁.rest := by
    intro s
    rcases path with p | ⟨p,no⟩
    · exact Set.disjoint_left.mp (o.short t ht lo hi).2 p s
    have l := o.f₁.rest_low.subset ⟨s,p⟩
    refine no (o.f₁.inner.vertices.symm.subset ?_)
    simp only [Depth.segment,Depth.Strip.two,mem_nodes,mem_cons,mem_append,not_mem_nil,
      or_false] at l ⊢
    tauto
  have strip : z ∈ o.cut.C ∨ z ∈ o.cut.A := by
    rcases ring with ((s | s) | s) | s
    · exact (Set.disjoint_left.mp (cores_apart tw.dis b b') (rest_core o.f₀ s) core).elim
    · exact .inr s
    · exact (off s).elim
    exact .inl s
  have pat : z ∈ σ.patch := strip.elim (o.cut.right_sub ·) (o.cut.left_sub ·)
  have deep : z ∉ o.h₁.core := fun p =>
    Set.disjoint_left.mp (deep_off' σ o.o₁ (by omega) (by omega)) p pat
  have col := path.resolve_right fun p => deep p.1
  have sub : o.h₁.core ⊆ b'.active.core := fun _ p =>
    (o.o₁.strict b'.nest b'.mid (by omega) (by omega) (by omega) p).1
  have mouth := o.f₁.in_mouth sub core deep (σ.on_lower pat core) off
  obtain ⟨⟨-,l⟩,-,⟨-,u⟩⟩ := mouths o.cut tw.dis o.pos
  have inj : Injective σ.g := by
    have s := σ.sorted
    split_ifs at s
    · exact s.injective
    exact s.injective
  have pin (s : ℕ) (hs : s < σ.w) (ne : s ≠ t) : z ≠ σ.pin false s := by
    rintro rfl
    rw [Paired.pin_second σ hs] at col
    exact Set.disjoint_left.mp ((tw.act 1).U.full_apart (by omega)
      fun eq : σ.g ⟨s,hs⟩ = σ.g ⟨t,ht⟩ => ne (congrArg Fin.val (inj eq)))
      (Channel.private_full (by omega) (by omega)
        (private_first _ (by omega) (by omega) (by omega) _)) col
  have nd : σ.box.O.Nodup := σ.ladder.lower_nd
  rw [show σ.box.O = _ from o.cut.lower] at nd
  rcases outer_arcs nd (strip.imp (fun s => u.subset ⟨s,core⟩) fun s => l.subset ⟨s,core⟩)
    mouth with p | p | p | p
  · exact pin (σ.l+k+1) (by omega) (by omega) (p.trans σ.atC)
  · exact pin o.y (by omega) (by omega) p
  · exact pin o.x (by omega) (by omega) p
  exact pin σ.l (by omega) (by omega) (p.trans σ.atR)

omit lo hi in
/-- (P5) The recorded pattern on the parent's gates. -/
theorem pattern {κ : ℕ} (le : κ ≤ ℓ) (cuts : a.Cuts D) (og : Oriented a.U e g) (ed : e ≤ d)
    (live : ∀ ⦃x y⦄, (pressed E T W K).Adj x y → x ∉ Z ∪ W)
    (tr : Shrink (pressed E T W K) K o.paid (Paired.held K σ))
    -- there are κ bars strictly between the spare ones
    (many : o.x+κ+3 ≤ o.y) :
    ∃ (F : Family n) (B : Chord n → Set V) (v : Fin n), Matching F ∧
      (Crosscap F κ ∨ Handle F κ) ∧ StrictMono (clock v ∘ (tw.col 0 ∘ o.col)) ∧
      (∀ j x, Marked F x → clock v (tw.col 0 (o.col j)) < clock v x) ∧
      Ear.Routes (internal E T) (a.region g) (a.U.stop (e-1)) F B ∧
      Aside a (tw.trim.twice tr) o.cell (tw.col 0 ∘ o.col) (tw.base 0+(r+c₁)) e F B := by
  have li := o.cut.li
  have jr := o.cut.jr
  have last := σ.last
  -- Use the bars x+2, …, x+κ+1.
  let I (s : Fin κ) : Fin σ.w := ⟨o.x+2+s,by omega⟩
  exact tw.record le cuts og ed live σ tr I
    (fun s s' lt => Fin.mk_lt_mk.mpr (Nat.add_lt_add_left lt _))
    (fun s => show σ.l < o.x+2+s by omega) (fun s => show o.x+2+s < σ.l+k+1 by omega)
    (o.cell_held tw.step.sub) o.col o.inc
    (o.side.imp (fun p j s => p j (I s)) fun p j s => p j (I s))
    (fun s => o.bar_miss (t := o.x+2+s) (by omega) (by omega))
    (fun s => o.first_miss (t := o.x+2+s) _ (by omega) (by omega))
    fun s => o.last_miss (t := o.x+2+s) _ (by omega) (by omega)

end Tie

#print axioms outer_arcs
#print axioms Fork.in_mouth
#print axioms Inside.trace
#print axioms Tie.bar_miss
#print axioms Tie.first_miss
#print axioms Tie.last_miss
#print axioms Tie.pattern
end GNRS.Tiles
