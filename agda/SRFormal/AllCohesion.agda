{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
-- Every module of the synthetic cohesive layer (Stage 13). `agda/build.sh` checks this file
-- after SRFormal/All.agda. --cohesion is infective, so these modules are not imported by All.agda.
module SRFormal.AllCohesion where

import SRFormal.Cohesion.Flat
import SRFormal.Cohesion.Axioms
import SRFormal.Cohesion.Discrete
import SRFormal.Cohesion.ShapeCircle
import SRFormal.Cohesion.NullLemmas
import SRFormal.Cohesion.FlatPath
import SRFormal.Cohesion.FlatConn
import SRFormal.Cohesion.U1Group
import SRFormal.Cohesion.U1Fibre
import SRFormal.Cohesion.ShapeBU1
import SRFormal.Cohesion.CoeqSet
import SRFormal.Cohesion.CircleU1
import SRFormal.Cohesion.Cited
import SRFormal.Cohesion.ShapeCover
import SRFormal.Cohesion.Rebase
import SRFormal.Cohesion.Forms
import SRFormal.Cohesion.FlatFib
import SRFormal.Cohesion.GoodFib
import SRFormal.Cohesion.Hexagon
import SRFormal.Cohesion.BU1Conn
import SRFormal.Cohesion.HexagonU1
import SRFormal.Cohesion.ClassSequences
import SRFormal.Cohesion.FibreGroups
import SRFormal.Cohesion.ClassGroups
import SRFormal.Cohesion.Deloop
import SRFormal.Cohesion.DeloopU1
import SRFormal.Cohesion.HexagonRecord
import SRFormal.Cohesion.ClassesU1
import SRFormal.Cohesion.FlatHolonomyU1
import SRFormal.Cohesion.FlatEM
import SRFormal.Cohesion.FlatHolonomyJ
import SRFormal.Cohesion.CoeffChange
import SRFormal.Cohesion.AeqU1
import SRFormal.Cohesion.HexagonLink
import SRFormal.Cohesion.CoefficientTruncated
import SRFormal.Cohesion.JGroup
import SRFormal.Cohesion.Stability
import SRFormal.Cohesion.VectorFactor
import SRFormal.Cohesion.TowerInput
import SRFormal.Cohesion.ExtractE
import SRFormal.Cohesion.TowerRegulator
import SRFormal.Cohesion.CircleClasses
import SRFormal.Cohesion.DeRhamU1
import SRFormal.Cohesion.DiamondClasses
import SRFormal.Cohesion.FlatOutputU1
import SRFormal.Cohesion.DeRhamU1Lift
import SRFormal.Cohesion.StableLayer
import SRFormal.Cohesion.EhatU1
import SRFormal.Cohesion.GaugeFixingLift
import SRFormal.Cohesion.GeneralG
import SRFormal.Cohesion.RationalRegulator
import SRFormal.Cohesion.RationalRegulatorProof
