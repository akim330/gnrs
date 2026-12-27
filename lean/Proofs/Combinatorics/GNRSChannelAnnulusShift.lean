import Proofs.Combinatorics.GNRSChannelAnnulusBase

/-!
# A selected band in a different ambient graph

Only the edges used on a specified interval of wheels and radial
paths are needed. Keep the original blocks and paths literally.
-/

namespace GNRS.Flat
open SimpleGraph Disc Set

variable {V : Type*} {G H : SimpleGraph V} {n d u q r a k : ℕ}

def Wheel.rehost (W : Wheel H n)
    (edge : ∀ x ∈ nodes W.rim, ∀ y ∈ nodes W.rim, H.Adj x y → G.Adj x y) : Wheel G n where
  count := W.count
  start := W.start
  stop := W.stop
  block := W.block
  line i := ⟨(W.line i).first,(W.line i).last,
    (W.line i).chain.imp_of_mem_imp (fun _ _ h m => edge _ (W.sub _ h) _ (W.sub _ m)),(W.line i).nd⟩
  join i j step := edge _ (W.sub i (W.line i).finish) _ (W.sub j (W.line j).start)
    (W.join i j step)
  apart := W.apart

namespace Channel

variable {C : Channel H n d}

/-- Local availability of the channel edges at rows u through u+q. -/
structure Live (C : Channel H n d) (G : SimpleGraph V) (u q : ℕ) : Prop where
  depth : u+q ≤ d
  edge : ∀ x ∈ C.band u q, ∀ y ∈ C.band u q, H.Adj x y → G.Adj x y

namespace Live

variable (h : C.Live G u q)

/-- Clipping at q supplies values after the end of the channel. -/
def row (r : ℕ) : Wheel G n :=
  (C.wheel (u+min r q)).rehost (fun x hx y hy => h.edge x
    (.inl ⟨_,by omega,by omega,hx⟩) y (.inl ⟨_,by omega,by omega,hy⟩))

theorem block (hr : r ≤ q) : (h.row r).block = (C.wheel (u+r)).block := by
  change (C.wheel (u+min r q)).block = _
  rw [min_eq_left hr]

theorem rim (hr : r ≤ q) : (h.row r).rim = (C.wheel (u+r)).rim := by
  unfold Wheel.rim
  rw [h.block hr]

include h in
private theorem path (hr : r < q) (i) :
    Line G (C.start (u+r) i) (C.stop (u+r) i)
      (Depth.segment (C.start (u+r) i) (C.mid (u+r) i) (C.stop (u+r) i)) := by
  have rt : u+r < d := by have := h.depth; omega
  have e := C.path _ rt i
  have sub : nodes (Depth.segment (C.start (u+r) i) (C.mid (u+r) i) (C.stop (u+r) i))
      ⊆ C.band u q := by
    intro z hz
    simp only [mem_nodes,Depth.segment,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | m | rfl
    · exact .inl ⟨u+r,by omega,by omega,(C.wheel _).sub _ (C.first _ rt i)⟩
    · exact .inr ⟨u+r,by omega,by omega,i,m⟩
    exact .inl ⟨u+r+1,by omega,by omega,(C.wheel _).sub _ (C.last _ rt i)⟩
  exact ⟨e.first,e.last,e.chain.imp_of_mem_imp (fun _ _ a b => h.edge _ (sub a) _ (sub b)),e.nd⟩

/-- The subchannel in the target graph. -/
def shift : Channel G n q where
  wheel := h.row
  start r := C.start (u+r)
  stop r := C.stop (u+r)
  mid r := C.mid (u+r)
  apart r hr s hs ne := by
    rw [h.rim hr,h.rim hs]
    have := h.depth
    exact C.apart _ (by omega) _ (by omega) (by omega)
  first r hr i := by
    rw [h.block hr.le]
    exact C.first _ (by have := h.depth; omega) _
  last r hr i := by
    rw [h.block hr]
    exact C.last (u+r) (by have := h.depth; omega) _
  path _ hr i := h.path hr i
  clear r hr i s hs := by
    rw [h.rim hs]
    have := h.depth
    exact C.clear _ (by omega) _ _ (by omega)
  disjoint r hr s hs i j ne := by
    have := h.depth
    exact C.disjoint _ (by omega) _ (by omega) _ _ (by omega)

theorem shift_rim (hr : r ≤ q) : (h.shift.wheel r).rim = (C.wheel (u+r)).rim :=
  h.rim hr

theorem shift_block (hr : r ≤ q) : (h.shift.wheel r).block = (C.wheel (u+r)).block :=
  h.block hr

theorem gate (ha : 1 ≤ a) : h.shift.stop (a-1) = C.stop (u+a-1) := by
  change C.stop (u+(a-1)) = _
  rw [show u+(a-1) = u+a-1 by omega]

theorem band_sub (fit : a+k ≤ q) : h.shift.band a k ⊆ C.band (u+a) k := by
  rintro z (⟨r,ar,rk,m⟩ | ⟨r,ar,rk,i,m⟩)
  · rw [h.shift_rim (rk.trans fit)] at m
    exact .inl ⟨u+r,by omega,by omega,m⟩
  exact .inr ⟨u+r,by omega,by omega,i,m⟩

#print axioms shift
#print axioms shift_rim
#print axioms shift_block
#print axioms gate
#print axioms band_sub

end Live
end Channel
end GNRS.Flat
