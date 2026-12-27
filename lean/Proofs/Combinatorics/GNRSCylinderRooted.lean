import Proofs.Combinatorics.GNRSCylinderUsable

/-!
# Prescribed gates and separated layers for two chosen circuits

Let a be the gate row and b the row at which the original
transaction is tested. The first a-1 layers are reserved
for rerouting. The paths beginning at the gates on a use
none of these layers.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

variable [Fintype V] {D₀ : Column.Rotation P} {L : List V} {σ : ℤ}

namespace Oriented
open Channel
variable {U : Channel P n d} {b q : ℕ}
  {h : Halo G Z K R D₀ (U.wheel b).rim}
  (u : Nest G Z K R D₀ U) (o : Oriented U b h)
variable {l : Halo G Z K R D₀ (U.wheel a).rim}
  (v : Oriented U a l)

include u v

lemma short (ad : a ≤ d) (i : Fin n) :
    U.column 1 a i ⊆ l.coreᶜ \ Halo.far K R :=
  fun _ m => ⟨l.free (v.toward ad le_rfl i) m, fun t => t (contained u le_rfl ad i m)⟩

lemma long (ha : 1 ≤ a) (ab : a < b) (bd : b ≤ d) (i : Fin n) :
    U.privatePath a b i ⊆ (Halo.far K R ∪ l.coreᶜ)ᶜ := by
  have bb : 1 ≤ b := by omega
  rintro x (rfl|m) (off|off)
  · exact off (u.near _ bb bd (U.stop_rim bb bd _))
  · exact off (v.behind u ha ab.le bd (U.stop_rim bb bd _))
  · exact off (contained u ha bd i m)
  exact off (v.after_core u ha bd i m)

include o in
theorem guide (ha : 1 < a) (ab : a < b) (bd : b ≤ d) :
    ∃ g : Route.Guide h.rest (Halo.far K R) l.coreᶜ (U.wheel b).rim.get (U.stop (a-1)),
      ∀ i, g.step i ∈ U.column 1 a i := by
  have aa : 1 ≤ a := by omega
  have bb : 1 ≤ b := by omega
  obtain ⟨port,mono,eq⟩ := (U.wheel b).index _ (U.stop_block bb bd)
  choose step first edge using U.enter ha (ab.le.trans bd)
  have single (i) (j) (m : (U.wheel b).rim.get j ∈ U.privatePath a b i) :
      port i = j := by
    apply (U.wheel b).neat.get_inj_iff.mp
    rw [eq]
    exact (m.resolve_right fun t => Set.disjoint_left.mp (U.column_rim bd i)
      t (List.get_mem _ _)).symm
  have gate (i) : U.stop (a-1) i ∈ U.privatePath a b i :=
    .inr ⟨a,le_rfl,ab,.inl (U.stop_block aa (by omega) _)⟩
  have foot (i) : (U.wheel b).rim.get (port i) ∈ U.privatePath a b i := .inl (eq i)
  exact ⟨⟨U.privatePath a b,port,step,mono,
    fun j no => no (v.behind u aa ab.le bd (List.get_mem _ j)),v.long u aa ab bd,
    fun _ _ ne => U.private_dis bb bd ne,o.path_conn u aa ab bd,gate,foot,single,
    fun i => v.short u (by omega) i (first i),
    fun i => (o.column_edge u le_rfl ab.le bd (first i) (edge i).symm).symm⟩,first⟩

include o in
theorem screen (ha : 1 < a) (ab : a < b) (bd : b ≤ d) (q' : q < a) (qn : q ≤ n) :
    ∃ g : Route.Guide h.rest (Halo.far K R) l.coreᶜ (U.wheel b).rim.get (U.stop (a-1)),
      Route.Screen g (U.column 1 a) (fun r : Fin q => nodes (U.wheel (r.val+1)).rim) := by
  obtain ⟨g,hg⟩ := o.guide u v ha ab bd
  refine ⟨g,qn,v.short u (by omega),o.usable u le_rfl ha ab.le bd,
    fun _ _ ne => U.columns (by omega) ne,hg,?_,?_,?_,?_,?_⟩
  · intro i x m
    exact ⟨l.free (v.before _ (by omega)) m,fun off => off (u.near _ (by omega) (by omega) m)⟩
  · exact fun _ => o.ring_conn u (by omega) (by omega) bd
  · intro i j ne
    exact U.apart _ (by omega) _ (by omega) (by omega)
  · intro r j
    let W := U.wheel (r.val+1)
    have m := (W.line j).start
    exact ⟨_,W.sub j m,_,Nat.succ_pos r.val,by omega,.inl m⟩
  intro r C c near dis
  obtain ⟨t,circuit⟩ := u.orient (r.val+1) (by omega) (by omega)
  exact h.shield t l (circuit.behind u (by omega) (by omega) (by omega)) c near dis

include o in
theorem rooted {k : ℕ} (ha : 2*k+2 < a) (ab : a < b) (bd : b ≤ d) (kn : 2*k+2 ≤ n)
    (big : 4 ≤ k) (m : Ear.Crooked h.rest S (U.wheel b).rim.get k) :
    Ear.Crooked h.rest (l.coreᶜ ∪ Set.range (U.stop (a-1))) (U.stop (a-1)) k := by
  obtain ⟨g,w⟩ := o.screen u v (by omega) ab bd ha kn
  have : NeZero n := ⟨by omega⟩
  exact w.rooted (h.band g.sub (fun _ _ => g.off)) big le_rfl m

#print axioms short
#print axioms long
#print axioms guide
#print axioms screen
#print axioms rooted

end Oriented
end GNRS.Flat
