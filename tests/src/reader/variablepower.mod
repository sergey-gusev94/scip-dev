# create the NL file via ampl -P -ogvariablepower variablepower.mod

var x >= 2, <= 3;
var y >= 2, <= 3;

minimize obj: x^y;
