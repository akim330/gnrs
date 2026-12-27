import Proofs.Combinatorics.GNRSRotateRoutes
import Proofs.Combinatorics.GNRSSurgeryState

/-!
# Rotating a pattern inside an active cell

A matching realized on the gates of row r of an active cell can be read
on any later row r', at least `rotateDepth m` rows farther out, with its
at most m marked sites renamed by any map that keeps their cyclic order.
The cell needs at least 2m columns. The same rotation and the same cuts
of the cell are used, and the new reserves are contained in the old ones
together with the band between the two rows.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles.Active
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Rotate

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z : Set V}
  {m n d r r' : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {F : Family n} {B : Chord n → Set V} {τ : Fin n → Fin n}

/-- The society inside row r meets the band starting there in gates only. -/
theorem region_band (c : a.Cuts D)
    {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r).rim} (o : Oriented a.U r l)
    (hr : 1 ≤ r) {q : ℕ} (room : r+q ≤ d) :
    a.region l ∩ a.U.band r q ⊆ Set.range (a.U.stop (r-1)) := by
  rintro x ⟨out|gate,b⟩
  · refine (out ?_).elim
    rcases b with ⟨s,rs,sq,w⟩|⟨s,rs,sq,i,w⟩
    · exact o.behind c.nest hr rs (by omega) w
    exact o.mid_core c.nest hr rs (by omega) i w
  exact gate

/-- Everything in the band before its last row lies inside that row. -/
theorem band_region
    {l' : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r').rim} (o' : Oriented a.U r' l')
    (rr : r ≤ r') (rd : r' ≤ d) {x : V} (b : x ∈ a.U.band r (r'-r))
    (off : x ∉ nodes (a.U.wheel r').rim) : x ∈ l'.coreᶜ := by
  rcases b with ⟨s,rs,sq,w⟩|⟨s,rs,sq,i,w⟩
  · have ne : s ≠ r' := fun e => off (e ▸ w)
    exact l'.free (o'.before s (by omega)) w
  exact l'.free (o'.inward rd (by omega) i) w

/-- Rotation of a given system of routes. -/
theorem rotate_routes (c : a.Cuts D)
    {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r).rim} (o : Oriented a.U r l)
    (p : Ear.Routes (internal E T) (a.region l) (a.U.stop (r-1)) F B) (h : Matching F)
    (few : (sites F).card ≤ m) (wide : 2*m ≤ n) (hr : 1 ≤ r)
    (long : r+rotateDepth m ≤ r') (rd : r' < d) (t : Turns (sites F : Set (Fin n)) τ) :
    ∃ (l' : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r').rim)
      (_ : Oriented a.U r' l') (B' : Chord n → Set V),
      Matching (Rotate.rename τ F) ∧
      Ear.Routes (internal E T) (a.region l') (a.U.stop (r'-1)) (Rotate.rename τ F) B' ∧
      ∀ q ∈ F, B q ⊆ B' (q.image τ) ∧ B' (q.image τ) ⊆ B q ∪ a.U.band r (r'-r) := by
  obtain ⟨l',o'⟩ := c.nest.orient r' (by omega) rd
  obtain ⟨B',s,h',sub,rim⟩ := move a.U p h few wide hr long rd.le
    (region_band c o hr (by omega)) (fun _ _ _ _ e => a.real e) t
  refine ⟨l',o',B',h',⟨?_,s.disjoint⟩,sub⟩
  intro q' hq'
  have body := s.route q' hq'
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hq'
  refine ⟨?_,body.conn,body.ends⟩
  -- A chord has marked sites, so the two rows are different.
  have lt : r < r' := by
    have two := h.two q hq
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < q.card by omega)
    have := Finset.card_pos.mpr ⟨i,mem_sites hq hi⟩
    unfold rotateDepth at long
    omega
  intro x hx
  by_cases on : x ∈ nodes (a.U.wheel r').rim
  · obtain ⟨i,_,e⟩ := rim q hq x hx on
    exact .inr ⟨_,e.symm⟩
  refine .inl ?_
  rcases (sub q hq).2 hx with old|new
  · exact o'.early c.nest o hr lt rd.le ((p.route q hq).sub old)
  exact band_region o' lt.le rd.le new on

/-- Rotation of a pattern. For each family with property Q, supply a
bound on its marked sites and an order preserving renaming giving Q'. -/
theorem Routed.rotate {Q Q' : Family n → Prop} (h : a.Routed r Q) (wide : 2*m ≤ n)
    (hr : 1 ≤ r) (long : r+rotateDepth m ≤ r') (rd : r' < d)
    (turn : ∀ F, Matching F → Q F → (sites F).card ≤ m ∧
      ∃ τ, Turns (sites F : Set (Fin n)) τ ∧ Q' (Rotate.rename τ F)) : a.Routed r' Q' := by
  obtain ⟨D,c,l,o,F,B,mat,q,p⟩ := h
  obtain ⟨few,τ,t,q'⟩ := turn F mat q
  obtain ⟨l',o',B',mat',p',_⟩ := rotate_routes c o p mat few wide hr long rd t
  exact ⟨D,c,l',o',_,B',mat',q',p'⟩

#print axioms region_band
#print axioms band_region
#print axioms rotate_routes
#print axioms Routed.rotate

end GNRS.Tiles.Active
