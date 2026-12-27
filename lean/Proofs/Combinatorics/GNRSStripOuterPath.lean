import Proofs.Combinatorics.GNRSStripStem

/-!
# A simple radial path from a charged attachment

The path is contained in one window with just the given vertex
added. It meets the old rim only at its original pin. Its final
portion, after leaving the cut wheel, is the actual radial path
in the channel.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R Z : Set V}
    {p w h k n d a c q t : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {M : Belt G S p w h k} {m : Marks M R} {W : Blocks w q}
    {i j l : Fin q} {A B : List V} {x y : V} {e rev : Bool} {o : Fin n}
    {f : Fin w → Fin n}


/-- Keep the selected column and its original list of vertices. -/
structure OuterPath (U : Channel G n d) (c : ℕ) (m : Marks M R) (W : Blocks w q)
    (Z : Set V) (i : Fin q) (t : ℕ) (x : V) where
  bank : Bool
  col : Fin w
  lane : Fin n
  inc : Buffered W i col
  pin : m.pin bank col.val = U.stop (c-1) lane
  path : List V
  line : Line G x (m.pin bank col.val) path
  within : nodes path ⊆ insert x (M.room W Z i)
  radial : U.leg (t+1) c lane <:+ path
  sole : ∀ v ∈ path, v ∈ R → v = m.pin bank col.val

namespace Approach
variable (u : Approach s m e o f rev B) (lo : a < t) (hi : t < c)
include u lo hi

lemma finish {j : Fin w} (b : Buffered W i j) (only : nodes (U.wheel c).rim = R)
    (route : Via G (insert x (M.room W Z i) \ s.openSide t) x (U.start t (f j))) :
    Nonempty (OuterPath U c m W Z i t x) := by
  obtain ⟨C,r,sub⟩ := route.line
  have ext := r.extend (U.stem_line hi s.size (f j)) (by
    intro z h k
    exact (List.mem_cons.mp k).resolve_right fun v => (sub h).2 (s.stem lo hi _ v))
  have up := u.usable (Z := Z) lo hi b
  refine ⟨⟨e,j,f j,b,u.pin _,C ++ U.stem t c (f j),by rw [u.pin]; exact ext,
    ?_,?_,u.terminal lo hi (fun _ h => (sub h).2) only⟩⟩
  · rw [nodes_append]
    exact union_subset (fun _ h => (sub h).1)
      (fun _ h => .inr (up (Survey.stem_leg hi _ h)))
  exact ⟨C ++ U.mid t (f j),by simp [Channel.stem]⟩

theorem outer (screen : M.Quiet W Z i) (free : Disjoint (nodes (U.wheel t).rim) Z)
    (test : Receives s m) (only : nodes (U.wheel c).rim = R)
    (paid : x ∈ Z) (outside : x ∉ s.openSide t) (meet : M.sees W Z i x) :
    Nonempty (OuterPath U c m W Z i t x) := by
  obtain ⟨y,start,on,p⟩ := u.contact lo hi screen free paid outside meet
  have hit := u.hit lo hi (by have := W.space i; omega)
  have sub : nodes (U.wheel t).rim ⊆ S \ Z :=
    fun _ m => ⟨s.available (.inl ⟨t,lo.le,by omega,m⟩),Set.disjoint_left.mp free m⟩
  obtain ⟨v,mark,r⟩ := screen.contact sub (U.wheel t).circuit.connected on start hit
  obtain ⟨j,b,h⟩ := Buffered.locate (sub r.finish.1).1 mark
  obtain ⟨e,o,f,rev,B,u',leg⟩ := test t lo hi j v r.finish.1 h
  have last := u'.along (Z := Z) lo hi b r.finish.1 leg
  apply u'.finish lo hi b only
  refine (p.mono ?_).trans ((r.mono ?_).trans (last.mono ?_))
  · exact fun _ h => ⟨h.1.imp_right Or.inl,h.2⟩
  · exact fun _ h => ⟨.inr h.2,Set.disjoint_right.mp (s.earlier t lo.le hi _ le_rfl) h.1⟩
  exact fun _ h => ⟨.inr h.1,h.2⟩

end Approach

namespace OuterPath

lemma suffix (p : OuterPath U c m W Z i t x) {r : ℕ} (room : t+r < c) :
    U.leg (c-r) c p.lane <:+ p.path := by
  have p' := p.radial
  rw [U.leg_split (r := c-r) (by omega : t+1 ≤ c-r) (by omega : c-r ≤ c)] at p'
  exact (List.suffix_append ..).trans p'

end OuterPath

#print axioms OuterPath
#print axioms Approach.finish
#print axioms Approach.outer
#print axioms OuterPath.suffix
end GNRS.Strip
