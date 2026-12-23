#!/bin/bash
# check.sh epbs|stock : assemble shared part + one adapter into one file and elaborate it
D=trial/adoption
if [ $1 = epbs ]; then H=$D/epbs_header.txt; P=$D/EpbsPart.lean; elif [ $1 = epbsctl ]; then H=$D/epbs_header.txt; P=$D/EpbsControl.lean; elif [ $1 = stockctl ]; then H=$D/stock_header.txt; P=$D/StockControl.lean; else H=$D/stock_header.txt; P=$D/StockPart.lean; fi
{ grep '^import' $D/Batch.lean; cat $H; grep -v '^import' $D/Batch.lean; cat $P; } > /tmp/All_$1.lean
time lake env lean /tmp/All_$1.lean 2>&1 | head -${2:-80}
