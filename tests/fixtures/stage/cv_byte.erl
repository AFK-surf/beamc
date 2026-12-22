-module(cv_byte).
-export([bin/1]).
bin(B) -> << <<(if C >= $A, C =< $Z -> C + 32; true -> C end)>> || <<C>> <= B >>.
