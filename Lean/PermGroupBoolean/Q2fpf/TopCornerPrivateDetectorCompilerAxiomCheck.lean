import PermGroupBoolean.Q2fpf.TopCornerPrivateDetectorCompiler

open PermGroupBoolean.Q2fpf

#check TopCornerOwner
#check privateWriter
#check privateSource
#check pairwise_writer_privacy

#check boundary_northWest
#check boundary_northEast
#check boundary_southWest
#check boundary_southEast
#check boundary_center

#check Ω
#check Ω_card
#check destinationToggle
#check destinationToggle_of_not_mem_Ω
#check destinationToggle_nonzero
#check toggleMap_isGMap
#check toggleMap_nonzero

#check compiledFun_apply_toggle_formula
#check compiledMap
#check compiledMap.toFun
#check compiledMap.isGMap
#check compiledMap.nowhereZero

#check H
#check ownerSigma
#check ownerSigma_mem_H

#check not_isGMap_H_northWest
#check not_isGMap_H_northEast
#check not_isGMap_H_southWest
#check not_isGMap_H_southEast
#check not_isGMap_H_center
#check packetAvoidance_endpoint

#check ExternalOwnerCoverCertificate
#check external_certificate_exact_symmetry_endpoint

#print axioms pairwise_writer_privacy
#print axioms boundary_northWest
#print axioms boundary_center
#print axioms destinationToggle_nonzero
#print axioms toggleMap_isGMap
#print axioms compiledMap
#print axioms packetAvoidance_endpoint
#print axioms external_certificate_exact_symmetry_endpoint
