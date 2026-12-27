import Proofs.Combinatorics.GNRSLiftTail
import Proofs.Combinatorics.GNRSGrowCarry
import Proofs.Combinatorics.GNRSFinishBase

/-!
# A child inherits the bounds of its parent

A surgery may leave one of the three bounds as it was. For example, a
split need not lower the number of successive handles. The new cell must
then satisfy the bound of the old cell. A pattern in the child is
returned to the old graph by the compression and extended along the
columns of the parent to the parent's gates. The columns keep their
cyclic order, so the same pattern appears there. No rotation is needed.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u
variable {V : Type u} [Fintype V] {E E' F : SimpleGraph V} {M M' : List V}
  {T T' Z Z' K W : Set V} {n d n' d' : ℕ} {a : Active E T Z M n d}
  {a' : Active E' T' Z' M' n' d'} {f : Fin n' → Fin n} {r r₀ e s : ℕ}
  {D : Column.Rotation a.P}
  {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}

/-- Move a pattern from row r of the child to row e of the parent. -/
theorem Inside.pushed (h : Inside a a' f r₀ e F K l) (p : Press (internal E T) F T K W)
    (cut : a.Cuts D) (o : Oriented a.U e l) (ed : e ≤ d) (hn : 0 < n')
    {Q : Family n' → Prop} {Q' : Family n → Prop} (lo : 1 ≤ r) (hi : r < d')
    (carry : ∀ (N : Family n') u v, Rides N f u v → Q N → Q' (relabel f N))
    (w : a'.Routed r Q) : a.Routed e Q' := by
  obtain ⟨D',c',l',o',N,B,m,q,routes⟩ := w
  obtain ⟨v,inc⟩ := h.order
  have room := h.room
  have inj : Function.Injective f := fun i j eq =>
    inc.injective (congrArg (clock v) eq)
  have rides := Rides.of_strictMono inc N hn
  -- Every reserve lies in the child, and hence among the kept vertices.
  have body {q} (hq : q ∈ N) : B q ⊆ T' := a'.route_cell lo hi.le l' m routes hq
  have kept {q} (hq : q ∈ N) : B q ⊆ K := (body hq).trans h.sub
  -- The child's gates are the first gates of the extensions.
  have gate (j : Fin n') :
      a'.U.stop (r-1) j ∈ a.U.privatePath (r₀+r) e (f j) := by
    rw [h.stop (r-1) (by omega) j,show r₀+(r-1) = r₀+r-1 by omega]
    exact private_first a.U (by omega) (by omega) ed (f j)
  have arms (j : Fin n') : a.U.privatePath (r₀+r) e (f j) ⊆ K :=
    (private_mono a.U (by omega) _).trans (h.columns j)
  have under {q} (hq : q ∈ N) : p.lift (B q) ⊆ l.coreᶜ := by
    intro x hx
    rcases p.extra _ (kept hq) hx with y | y
    · exact h.under (.inl (body hq y))
    exact h.under (.inr y.1)
  refine ⟨D,cut,l,o,relabel f N,
    extended (fun j => a.U.privatePath (r₀+r) e (f j)) f (fun q => p.lift (B q)),
    rides.matching m,carry _ _ _ rides q,?_⟩
  apply extend inj m
  · exact fun q hq x hx => .inl (under hq hx)
  · exact fun q hq => p.conn _ (kept hq)
      ((routes.route q hq).conn.mono fun x y adj => h.edges adj)
  · exact fun q hq t ht ne => p.apart _ (kept hq) _ (kept ht) (routes.disjoint q hq t ht ne)
  · exact fun q hq i x => under hq x (a.gate_core l (by omega) ed i)
  · exact fun j => a.arm_region o ed _ _
  · exact fun j => a.arm_conn (by omega) ed _
  · exact fun i j ne => private_apart a.U (by omega) ed (inj.ne ne)
  · exact fun i j => private_gate a.U (by omega) ed
  · intro q hq j hj
    exact ⟨_,p.keep _ (kept hq) (((routes.route q hq).ends j).mpr hj),gate j⟩
  intro q hq j hj
  apply p.miss (kept hq) (arms j)
  apply Set.disjoint_left.mpr
  intro x hx far
  rcases (routes.route q hq).sub hx with y | ⟨i,rfl⟩
  · exact Set.disjoint_left.mp (h.tail r lo hi D' l' o' j) far ⟨body hq hx,y⟩
  -- A gate on this route belongs to a different column.
  have mem := ((routes.route q hq).ends i).mp hx
  have ne : f i ≠ f j := inj.ne fun eq => hj (eq ▸ mem)
  exact Set.disjoint_left.mp (private_apart a.U (by omega) ed ne) (gate i) far

/-- A bound for a pattern that survives relabelling is inherited. -/
theorem Inside.free (h : Inside a a' f r₀ e F K l) (p : Press (internal E T) F T K W)
    (cut : a.Cuts D) (o : Oriented a.U e l) (ed : e + s ≤ d) (hs : 0 < s) (hn : 0 < n')
    {Q : Family n' → Prop} {Q' : Family n → Prop}
    (carry : ∀ (N : Family n') u v, Rides N f u v → Q N → Q' (relabel f N))
    (free : a.Free s Q') : a'.Free s Q := by
  intro r lo hi w
  have room := h.room
  exact free e (by omega) ed (h.pushed p cut o (by omega) hn lo (by omega) carry w)

theorem Inside.thick (h : Inside a a' f r₀ e F K l) (p : Press (internal E T) F T K W)
    (cut : a.Cuts D) (o : Oriented a.U e l) (ed : e + s ≤ d) (hs : 0 < s) (hn : 0 < n')
    {κ g : ℕ} (free : a.Free s (Thick κ g)) : a'.Free s (Thick κ g) :=
  h.free p cut o ed hs hn (fun _ _ _ ride q => ride.successive q) free

theorem Inside.nested (h : Inside a a' f r₀ e F K l) (p : Press (internal E T) F T K W)
    (cut : a.Cuts D) (o : Oriented a.U e l) (ed : e + s ≤ d) (hs : 0 < s) (hn : 0 < n')
    {q : ℕ} (free : a.Free s (Nested · q)) : a'.Free s (Nested · q) :=
  h.free p cut o ed hs hn (fun _ _ _ ride q => ride.nested q) free

#print axioms Inside.pushed
#print axioms Inside.free
#print axioms Inside.thick
#print axioms Inside.nested

end GNRS.Tiles
