{-# OPTIONS --cubical --safe --guardedness --cohesion #-}
-- Every module of the synthetic cohesive layer (Stage 13). `agda/build.sh` checks this file
-- after SRFormal/All.agda. --cohesion is infective, so these modules are not imported by All.agda.
module SRFormal.AllCohesion where

import SRFormal.Cohesion.Flat
import SRFormal.Cohesion.Axioms
import SRFormal.Cohesion.Discrete
import SRFormal.Cohesion.ShapeCircle
