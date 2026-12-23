#!/bin/bash
# check.sh epbs|stock|epbsctl|stockctl : assemble the shared part and one adapter, and elaborate it
D=${D:-trial/safety}
case $1 in epbs) H=epbs_header.txt; P=EpbsPart;; epbsctl) H=epbs_header.txt; P=EpbsControl;;
 stock) H=stock_header.txt; P=StockPart;; stockctl) H=stock_header.txt; P=StockControl;; esac
{ if [[ $1 != *ctl ]]; then grep '^import' $D/Core.lean; fi; cat $D/$H; if [[ $1 != *ctl ]]; then grep -v '^import' $D/Core.lean; fi; cat $D/$P.lean; } > /tmp/Sl_$1.lean
time lake env lean /tmp/Sl_$1.lean 2>&1 | head -${2:-90}
