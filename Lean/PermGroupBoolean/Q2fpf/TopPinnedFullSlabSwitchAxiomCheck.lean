import PermGroupBoolean.Q2fpf.TopPinnedFullSlabSwitch

open PermGroupBoolean
open PermGroupBoolean.Q2fpf
open PermGroupBoolean.Q2fpf.TopPinnedMixedShorePatch
open PermGroupBoolean.Q2fpf.TopPinnedFullSlabSwitch
open PermGroupBoolean.Q2fpf.TopPinnedFullSlabSwitch.Packet

#check switchBaseMap
#check switchFinalMap
#check NoncentralFinalReplayLedger
#check NoncentralFinalReplayLedger.replay
#check Packet
#check Packet.centralOwner
#check Packet.r
#check Packet.baselineMap
#check Packet.finalMap
#check Packet.isSelectedDestination
#check Packet.saturatedBranch
#check Packet.q_ne_r
#check Packet.finalMap_apply_rep_q
#check Packet.finalMap_apply_rep_r
#check Packet.finalMap_apply_rep_r_nonTop
#check Packet.finalMap_eq_baselineMap_of_not_r
#check Packet.finalMap_eq_baseline_of_nonzero
#check Packet.QAffectedNNOwner
#check Packet.nnFinalFailedEquation
#check Packet.qAffectedNNFinalFailedEquation
#check Packet.centralFinalFailedEquation
#check Packet.forall_finalFailedEquation
#check Packet.symm_eq
#check Packet.fpfRepresentable

#print axioms switchFinalMap
#print axioms Packet.finalMap
#print axioms Packet.finalMap_apply_rep_q
#print axioms Packet.finalMap_apply_rep_r
#print axioms Packet.qAffectedNNFinalFailedEquation
#print axioms Packet.centralFinalFailedEquation
#print axioms Packet.forall_finalFailedEquation
#print axioms Packet.symm_eq
#print axioms Packet.fpfRepresentable
