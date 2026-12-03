//version3
//this version should have the nullNode type different for
//the mainNode and the little nodes

abstract sig mainLine{}

sig mainNode extends mainLine {
	nextMainNode: one mainLine,
	root: one littleLine,
	hasNodes: set littleNode,
	hasNullNode : one littleNullNode
}

one sig mainNullNode extends mainLine{}

abstract sig littleLine {}

sig littleNode extends littleLine { 
	nextLittleNode :one littleLine
}

sig littleNullNode extends littleLine {}

fact {
	
	//mainLine is connected
	one k:mainLine |  k.*nextMainNode = mainLine
	
	//hasNodes and hasNullNode properties
	all r: mainNode |{r.hasNodes+ r.hasNullNode} = r.root.*nextLittleNode

	//every littleNode is either a root or has exactly one parent
	all k:littleLine | one r:mainNode |
			k in r.root or k in {r.hasNodes+ r.hasNullNode}

}
run {} for 20 
