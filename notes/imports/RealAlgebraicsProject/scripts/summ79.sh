#!/bin/sh
# summ79.sh <r> <seed>: classify converged real solutions (signatures, triples) and their S_9 stabilisers
r=$1; sd=$2
python3 rcls79.py $r $sd > cls_r${r}_${sd}.txt
ks=$(awk '{print $1}' cls_r${r}_${sd}.txt | paste -sd,)
[ -n "$ks" ] && python3 stab79.py r $r $sd $ks > stab_r${r}_${sd}.txt
paste -d'|' cls_r${r}_${sd}.txt stab_r${r}_${sd}.txt | awk -F'|' '{split($1,a," "); print}' | sed -E 's/triples \[[^]]*(\]\])?[^]]*\]/TRIPLES/' | cut -c1-200
